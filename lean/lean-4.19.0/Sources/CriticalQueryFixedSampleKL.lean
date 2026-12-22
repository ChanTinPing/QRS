module

public import CriticalQueryFixedSampleMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-!
# Genuine conditional KL budget for sampling without replacement

After an exact membership trace on B, one more genuine unseen retained bit
is Bernoulli with the remaining quota divided by the remaining universe.
Averaging its KL divergence to the fixed iid comparator over the actual prior
answers costs at most |B|/(N-|B|)^2, uniformly over the particular labels in B.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

def xlog (a b : ℝ) : ℝ := if a = 0 then 0 else a * Real.log (a/b)

def bernKL (a b : ℝ) : ℝ := xlog a b + xlog (1-a) (1-b)

theorem xlog_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    xlog a b ≤ a*(a/b - 1) := by
  by_cases h : a = 0
  · simp [h,xlog]
  · rw [xlog, _root_.ite_eq_right h]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ha

theorem bernKL_le_chi (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b < 1) :
    bernKL a b ≤ (a-b)^2 / (b*(1-b)) := by
  unfold bernKL
  apply (add_le_add (xlog_le _ _ ha hb) (xlog_le _ _ (by linarith) (by linarith))).trans
  apply le_of_eq
  field_simp [hb.ne', show 1-b ≠ 0 by linarith]
  ring

/-- The exact next-bit comparator after the already answered batch B. -/
def afterRate (U B S : Finset V) (k : ℕ) : ℝ :=
  ((k : ℝ) - (S ∩ B).card) / (U \ B).card

theorem afterRate_bounds (U B S : Finset V) (k : ℕ) (hS : S ∈ U.powersetCard k)
    (hB : B.card < U.card) :
    0 ≤ afterRate U B S k ∧ afterRate U B S k ≤ 1 := by
  have he := mem_powersetCard.mp hS
  have hSU : S \ B ⊆ U \ B := by
    intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨he.1 hx',hn⟩
  have hsplit := card_union_of_disjoint (disjoint_sdiff_inter S B)
  rw [sdiff_union_inter,he.2] at hsplit
  have hcast' : (k : ℝ) = ((S \ B).card : ℝ) + (S ∩ B).card := by
    exact_mod_cast hsplit
  have hcast : ((k : ℝ) - (S ∩ B).card) = (S \ B).card := by linarith
  have hPos : (0 : ℝ) < (U \ B).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty_of_card_lt_card hB)
  rw [afterRate,hcast]
  exact ⟨by positivity, (div_le_one hPos).mpr (by exact_mod_cast card_le_card hSU)⟩

theorem afterRate_diff (U B S : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hB : B.card < U.card) :
    let q := (k : ℝ)/U.card
    afterRate U B S k - q =
      -( ((S ∩ B).card : ℝ) - B.card*q ) / (U \ B).card := by
  let N : ℝ := U.card
  let m : ℝ := B.card
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.zero_lt_of_lt hB
  have hNm : 0 < N-m := by
    dsimp [N,m]
    exact sub_pos.mpr (by exact_mod_cast hB)
  have he : ((U \ B).card : ℝ) = N-m := by
    dsimp [N,m]
    rw [card_sdiff_of_subset hBU, Nat.cast_sub (card_le_card hBU)]
  change afterRate U B S k - (k : ℝ)/N =
    -(((S ∩ B).card : ℝ) - m*((k : ℝ)/N)) / (U \ B).card
  rw [afterRate,he]
  field_simp [hN.ne',hNm.ne']
  ring

/-- Averaged next-query entropy, with the actual hypergeometric previous bits.
No asymptotic bound nor independence of the already queried sites is assumed. -/
theorem averaged_next_bernKL_le (U B : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hB : B.card < U.card) (hk : k+1 < U.card) :
    sliceMean U (k+1) (fun S => bernKL (afterRate U B S (k+1)) (((k : ℝ)+1)/U.card)) ≤
      (B.card : ℝ) / ((U \ B).card : ℝ)^2 := by
  let q := ((k : ℝ)+1)/U.card
  let C : ℝ := (U \ B).card
  have hC : 0 < C := by
    dsimp [C]
    rw [card_sdiff_of_subset hBU]
    exact_mod_cast Nat.sub_pos_of_lt hB
  have hN : (0 : ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hN).mpr (by exact_mod_cast hk)
  have hqp : 0 < q*(1-q) := mul_pos hq0 (by linarith)
  let f := fun S : Finset V => (((S ∩ B).card : ℝ)-B.card*q)^2
  let t := (C^2*(q*(1-q)))⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hBnd (S : Finset V) (hS : S ∈ U.powersetCard (k+1)) :
      bernKL (afterRate U B S (k+1)) q ≤ t * f S := by
    have hAS := afterRate_bounds U B S (k+1) hS hB
    have he := afterRate_diff U B S (k+1) hBU hB
    simp only [Nat.cast_add,Nat.cast_one] at he
    apply (bernKL_le_chi _ _ hAS.1 hAS.2 hq0 hq1).trans
    rw [he,div_pow,neg_sq]
    change f S / C^2 / (q*(1-q)) ≤ t * f S
    rw [div_div, div_eq_mul_inv]
    exact le_of_eq (mul_comm _ _)
  calc
    _ ≤ sliceMean U (k+1) (fun S => t*f S) := by
      unfold sliceMean
      exact div_le_div_of_nonneg_right (sum_le_sum hBnd) (by positivity)
    _ = t * sliceMean U (k+1) f := sliceMean_smul _ _ _ _
    _ ≤ t * (B.card*q*(1-q)) := mul_le_mul_of_nonneg_left
      (hypergeom_var_le U B k hBU hk.le) ht
    _ = _ := by
      change (C^2*(q*(1-q)))⁻¹ * (B.card*q*(1-q)) = (B.card : ℝ)/C^2
      field_simp [hC.ne',hq0.ne',show 1-q ≠ 0 by linarith]



/-- For an actual queried batch whose revealed labels include some with
multiple old endpoints, probability of observing any such child is bounded
by its first moment. It uses actual uniform retained labels, not a comparison
model's nominal density. -/
theorem actual_multitag_probability (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (old U : Finset V) (k : ℕ) (hk : k ≤ U.card) :
    let bad := (hostHits G x U).filter (fun z => 2 ≤ (hostHits G z old).card)
    sliceMean U k (fun S => if (S ∩ bad).Nonempty then 1 else 0) ≤
      bad.card * ((k : ℝ)/U.card) :=
  conditional_mark_collision_bound U _ k
    ((filter_subset _ _).trans (filter_subset _ _)) hk


/-- The rate used above is literally the next true label's conditional
probability given any specific compatible membership assignment H. -/
theorem afterRate_exact_given_batch (U B H : Finset V) (k : ℕ) (x : V)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k) (hkU : k ≤ U.card)
    (hquota : k-H.card ≤ (U \ B).card) (hx : x ∈ U \ B)
    (hm : sliceMean U k (fun S => if S ∩ B = H then 1 else 0) ≠ 0) :
    sliceMean U k (fun S => if S ∩ B = H then indicator S x else 0) /
      sliceMean U k (fun S => if S ∩ B = H then 1 else 0) =
      ((k : ℝ)-H.card)/(U \ B).card := by
  have hc := sliceMean_batch U B H k hBU hHB hkH hkU hquota (fun _ => (1 : ℝ))
  rw [sliceMean_one _ _ hquota,mul_one] at hc
  have h := sliceMean_batch U B H k hBU hHB hkH hkU hquota (fun S => indicator S x)
  have he (S : Finset V) : indicator (S \ B) x = indicator S x := by
    simp [indicator,(mem_sdiff.mp hx).2]
  simp only [he] at h
  rw [h,← hc,mul_div_cancel_left₀ _ hm, one_label _ _ _ hx hquota,
    Nat.cast_sub hkH]

/-- Summing true averaged next-bit KL charges over any prescribed family of
prefixes of sizes i<m. At sparse batches, where m≪N, this is O((m/N)^2).
This is the scalar sum; identifying the whole vector's entropy with this
sum uses the separately stated relative-entropy chain rule. -/
theorem all_next_KL_charges (U : Finset V) (m k : ℕ) (seen : Fin m → Finset V)
    (hsub : ∀ i, seen i ⊆ U) (hcard : ∀ i, (seen i).card ≤ m)
    (hm : m < U.card) (hk : k+1 < U.card) :
    (∑ i, sliceMean U (k+1) (fun S =>
        bernKL (afterRate U (seen i) S (k+1)) (((k : ℝ)+1)/U.card))) ≤
      ((m : ℝ)/((U.card : ℝ)-m))^2 := by
  have hN : 0 < (U.card : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  have hq (i : Fin m) : ((U \ seen i).card : ℝ) ≥ (U.card : ℝ) - m := by
    rw [card_sdiff_of_subset (hsub i),Nat.cast_sub (card_le_card (hsub i))]
    linarith [show ((seen i).card : ℝ) ≤ m by exact_mod_cast hcard i]
  calc
    _ ≤ ∑ i, ((seen i).card : ℝ) / ((U \ seen i).card : ℝ)^2 :=
      sum_le_sum (fun i _ => averaged_next_bernKL_le U (seen i) k
        (hsub i) ((hcard i).trans_lt hm) hk)
    _ ≤ ∑ _i : Fin m, (m : ℝ) / ((U.card : ℝ)-m)^2 := by
      apply sum_le_sum
      intro i _
      have ha : ((seen i).card : ℝ) ≤ m := by exact_mod_cast hcard i
      have hbb : 0 < ((U \ seen i).card : ℝ) := hN.trans_le (hq i)
      gcongr
      exact hq i
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,div_pow]; ring
#print axioms afterRate_exact_given_batch
#print axioms all_next_KL_charges

#print axioms actual_multitag_probability
#print axioms bernKL_le_chi
#print axioms averaged_next_bernKL_le
end
end JSP960.CriticalQuery.FixedSample

