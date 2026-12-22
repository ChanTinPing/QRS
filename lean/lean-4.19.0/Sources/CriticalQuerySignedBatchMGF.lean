module

public import CriticalQueryFixedSampleOrderedKL
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

/-!
# Signed query MGFs under the genuine fixed-size sample
The exact without-replacement Doob increment combines a fresh bit with the
remaining score sum. Its coefficient stays uniformly bounded even for
mixed-sign tests. This is the scalar finite-population input of the FIFO
active-cohort proof, not an independent-reference assumption.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

def bitValue (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq V] in
theorem yesOf_card_cast (x : V) (b : Bool) :
    ((yesOf x b).card : ℝ) = bitValue b := by cases b <;> simp [yesOf,bitValue]

theorem bitValue_decide (S : Finset V) (x : V) :
    bitValue (decide (x ∈ S)) = indicator S x := by
  simp [bitValue,indicator]

/-- One genuinely centered Bernoulli emission, including p=0 or p=1. -/
theorem centered_bernoulli_exp_le (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : |t| ≤ 1) :
    (1-p)*Real.exp (t*(0-p)) + p*Real.exp (t*(1-p)) ≤ Real.exp (p*t^2) := by
  have ht0 : |t*(0-p)| ≤ 1 := by
    rw [abs_mul,zero_sub,abs_neg,abs_of_nonneg hp]
    nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left hp1 (abs_nonneg t)]
  have ht1 : |t*(1-p)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-p by linarith)]
    nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left (show 1-p≤1 by linarith) (abs_nonneg t)]
  have hExp (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1+x+x^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le hx
    linarith [(abs_le.mp h).2]
  calc
    _ ≤ (1-p)*(1+t*(0-p)+(t*(0-p))^2) + p*(1+t*(1-p)+(t*(1-p))^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hExp _ ht0) (by linarith))
        (mul_le_mul_of_nonneg_left (hExp _ ht1) hp)
    _ = 1 + p*t^2 - (p*t)^2 := by ring
    _ ≤ 1 + p*t^2 := by linarith [sq_nonneg (p*t)]
    _ ≤ Real.exp (p*t^2) := by simpa only [add_comm] using Real.add_one_le_exp (p*t^2)

omit [DecidableEq V] in
theorem sum_list_score_abs (h : V → ℝ) (xs : List V) (b : ℝ)
    (hBound : ∀ x ∈ xs, |h x| ≤ b) :
    |(xs.map h).sum| ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hx : |h x| ≤ b := hBound x (by simp)
    have hxs := ih (fun y hy => hBound y (List.mem_cons_of_mem _ hy))
    exact (abs_add_le _ _).trans ((add_le_add hx hxs).trans_eq (by ring))

def rawScore (h : V → ℝ) (xs : List V) (S : Finset V) : ℝ :=
  (xs.map (fun x => h x*indicator S x)).sum

def centeredScore (h : V → ℝ) (xs : List V) (U : Finset V) (k : ℕ) (S : Finset V) : ℝ :=
  rawScore h xs S - ((k : ℝ)/U.card)*(xs.map h).sum

def stepCoefficient (h : V → ℝ) (x : V) (xs : List V) (U : Finset V) : ℝ :=
  h x - (xs.map h).sum/(U.erase x).card

theorem stepCoefficient_abs_le (h : V → ℝ) (x : V) (xs : List V) (U : Finset V) (b : ℝ)
    (hb : 0 ≤ b) (hbound : ∀ y ∈ x::xs, |h y| ≤ b)
    (hcard : xs.length ≤ (U.erase x).card) (hU : 0 < (U.erase x).card) :
    |stepCoefficient h x xs U| ≤ 2*b := by
  have hcard' : (xs.length : ℝ) ≤ (U.erase x).card := by exact_mod_cast hcard
  have hU' : (0 : ℝ) < (U.erase x).card := by exact_mod_cast hU
  have htail : |(xs.map h).sum/(U.erase x).card| ≤ b := by
    rw [abs_div,abs_of_pos hU']
    apply (div_le_iff₀ hU').mpr
    exact (sum_list_score_abs h xs b (fun y hy => hbound y (List.mem_cons_of_mem _ hy))).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hcard' hb])
  unfold stepCoefficient
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by
    rw [abs_neg]
    linarith [hbound x (List.mem_cons_self),htail])

/-- The exact true finite-population Doob identity on every supported
sample. The yet-unread coordinates remain a uniform smaller slice. -/
theorem centeredScore_split (h : V → ℝ) (x : V) (xs : List V) (U S : Finset V) (k : ℕ)
    (hx : x ∈ U) (hxnot : x ∉ xs) (hU : 0 < (U.erase x).card)
    (hS : S ∈ U.powersetCard k) :
    let b := decide (x ∈ S)
    centeredScore h (x::xs) U k S =
      ((bitValue b)-((k : ℝ)/U.card)) * stepCoefficient h x xs U +
        centeredScore h xs (U.erase x) (k-(yesOf x b).card) (S.erase x) := by
  let b := decide (x ∈ S)
  have hK := (head_four_budget U S k x b hS rfl).1
  have heU : ((U.erase x).card : ℝ)+1 = U.card := by exact_mod_cast card_erase_add_one hx
  have hN : (0 : ℝ) < (U.erase x).card := by exact_mod_cast hU
  have hN' : (0 : ℝ) < U.card := by linarith
  have htail : rawScore h xs (S.erase x) = rawScore h xs S := by
    unfold rawScore
    congr 1
    apply List.map_congr_left
    intro y hy
    have hxy : y ≠ x := fun he => hxnot (he ▸ hy)
    simp [indicator,hxy]
  change centeredScore h (x::xs) U k S =
    (bitValue b-(k : ℝ)/U.card)*stepCoefficient h x xs U +
      centeredScore h xs (U.erase x) (k-(yesOf x b).card) (S.erase x)
  simp only [centeredScore,stepCoefficient,htail,Nat.cast_sub hK,yesOf_card_cast]
  simp only [rawScore,List.map_cons,List.sum_cons]
  rw [← bitValue_decide S x]
  have hb : bitValue (decide (x ∈ S)) = bitValue b := rfl
  rw [hb]
  generalize hM : ((U.erase x).card : ℝ) = M at *
  generalize hN0 : (U.card : ℝ) = N at *
  rw [← heU]
  have hM1 : M + 1 ≠ 0 := by linarith
  field_simp [hN.ne',hM1]
  ring


/-- Exponential moment from the true finite slice. Here qbar is an upper
bound k/(N-m) on *every* conditional positive bit, not just its original
marginal k/N. The signs of all weights can be arbitrary. -/
theorem signed_batch_mgf_cap (h : V → ℝ) (xs : List V) (U : Finset V) (k : ℕ)
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ U)
    (hsize : xs.length < U.card) (hk : k ≤ U.card) (b qbar θ : ℝ)
    (hb : 0 ≤ b) (hqbar : 0 ≤ qbar)
    (hcap : (k : ℝ) ≤ qbar * ((U.card-xs.length : ℕ) : ℝ))
    (htheta : |θ| * (2*b) ≤ 1) (hbound : ∀ x ∈ xs, |h x| ≤ b) :
    sliceMean U k (fun S => Real.exp (θ * centeredScore h xs U k S)) ≤
      Real.exp (4*θ^2*b^2*qbar*xs.length) := by
  classical
  induction xs generalizing U k with
  | nil =>
    simp [centeredScore,rawScore,sliceMean_one U k hk]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs (y : V) (hy : y ∈ xs) : y ∈ U.erase x :=
      mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hn).1 (e ▸ hy),hs y (by simp [hy])⟩
    have hUc := card_erase_add_one hx
    have hsize' : xs.length < (U.erase x).card := by
      simp only [List.length_cons] at hsize
      omega
    have heq : U.card-(x::xs).length = (U.erase x).card-xs.length := by
      simp only [List.length_cons]; omega
    let q := (k : ℝ)/U.card
    let g := stepCoefficient h x xs U
    let c := 4*θ^2*b^2*qbar
    have hU0 : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq1 : q ≤ 1 :=
      (div_le_one hU0).mpr (by exact_mod_cast hk)
    have hqQ : q ≤ qbar := by
      apply (div_le_iff₀ hU0).mpr
      apply hcap.trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le U.card (x::xs).length) hqbar
    have hg : |g| ≤ 2*b :=
      stepCoefficient_abs_le h x xs U b hb hbound hsize'.le (by omega)
    have ht : |θ*g| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans htheta
    let F : Bool → Finset V → ℝ := fun a S =>
      Real.exp (θ*g*(bitValue a-q)) *
        Real.exp (θ*centeredScore h xs (U.erase x) (k-(yesOf x a).card) S)
    have hF : sliceMean U k (fun S => Real.exp (θ*centeredScore h (x::xs) U k S)) =
        sliceMean U k (fun S => F (decide (x ∈ S)) (S.erase x)) := by
      unfold sliceMean
      congr 1
      apply sum_congr rfl
      intro S hS
      change Real.exp (θ*centeredScore h (x::xs) U k S) = F (decide (x ∈ S)) (S.erase x)
      rw [centeredScore_split h x xs U S k hx (List.nodup_cons.mp hn).1 (by omega) hS]
      simp only [F, g, q, mul_add, Real.exp_add]
      congr 2
      ring
    have hd : (1-q)*Real.exp (θ*g*(0-q)) + q*Real.exp (θ*g*(1-q)) ≤ Real.exp c := by
      apply (centered_bernoulli_exp_le q (θ*g) hq0 hq1 ht).trans
      apply Real.exp_le_exp.mpr
      have hgsq : g^2 ≤ 4*b^2 := by
        have h := mul_le_mul hg hg (abs_nonneg _) (by positivity : 0 ≤ 2*b)
        rw [← pow_two, sq_abs, ← pow_two] at h
        nlinarith
      have ht2 : 0 ≤ θ^2 := sq_nonneg _
      have he1 := mul_le_mul_of_nonneg_left hgsq ht2
      have he2 := mul_le_mul_of_nonneg_left he1 hq0
      have he3 := mul_le_mul_of_nonneg_right hqQ (show 0 ≤ θ^2*(4*b^2) by positivity)
      dsimp [c]
      nlinarith
    have hBin (a : Bool) :
        (if a then q else 1-q) * sliceMean (U.erase x) (k-(yesOf x a).card) (F a) ≤
          (if a then q else 1-q) * Real.exp (θ*g*(bitValue a-q)) *
               Real.exp (c*xs.length) := by
      have ha0 : 0 ≤ (if a then q else 1-q) := by cases a <;> simp [hq0,hq1]
      by_cases hk' : k-(yesOf x a).card ≤ (U.erase x).card
      · have hC' : ((k-(yesOf x a).card : ℕ) : ℝ) ≤ qbar *
            (((U.erase x).card-xs.length : ℕ) : ℝ) := by
          rw [← heq]
          exact (by exact_mod_cast Nat.sub_le k (yesOf x a).card :
            ((k-(yesOf x a).card : ℕ) : ℝ) ≤ k).trans hcap
        have ht' := ih (U.erase x) (k-(yesOf x a).card) (List.nodup_cons.mp hn).2 hxs
          hsize' hk' hC' (fun y hy => hbound y (List.mem_cons_of_mem _ hy))
        change sliceMean (U.erase x) (k-(yesOf x a).card)
          (fun S => Real.exp (θ*centeredScore h xs (U.erase x) (k-(yesOf x a).card) S)) ≤
            Real.exp (c*xs.length) at ht'
        simp only [F,sliceMean_smul,← mul_assoc]
        exact mul_le_mul_of_nonneg_left ht' (by positivity)
      · have hf (S : Finset V) (hS : S ∈ U.powersetCard k) : S ∩ {x} ≠ yesOf x a :=
          fun he => hk' (head_four_budget U S k x a hS ((head_contains_iff S x a).mp he)).2
        have hz : sliceMean U k (fun S => if S ∩ {x} = yesOf x a then (1:ℝ) else 0) = 0 := by
          unfold sliceMean
          rw [sum_eq_zero (fun S hS => ite_eq_right (hf S hS)),zero_div]
        have hu : (if a then q else 1-q) = 0 :=
          (bits_head_weight U k x hx hk a).symm.trans hz
        rw [hu,zero_mul,zero_mul,zero_mul]
    rw [hF,sliceMean_head U k x hx hk F]
    have hsum := sum_le_sum (s := (univ : Finset Bool)) (fun a _ => hBin a)
    apply hsum.trans
    simp only [← sum_mul,Fintype.sum_bool,bitValue,Bool.false_eq_true,ite_false,ite_true]
    have hf := mul_le_mul_of_nonneg_right hd (Real.exp_nonneg (c*xs.length))
    apply (by simpa only [add_comm] using hf :
      (q*Real.exp (θ*g*(1-q)) + (1-q)*Real.exp (θ*g*(0-q))) * Real.exp (c*xs.length)
        ≤ Real.exp c * Real.exp (c*xs.length)).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,c]
    ring

/-- Useful form in the actual host: a stopped batch of m new-neighbor
candidates receives the factor exp(4 θ² b² m k/(N-m)). -/
theorem signed_batch_mgf (h : V → ℝ) (xs : List V) (U : Finset V) (k : ℕ)
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ U)
    (hsize : xs.length < U.card) (hk : k ≤ U.card) (b θ : ℝ) (hb : 0 ≤ b)
    (htheta : |θ| * (2*b) ≤ 1) (hbound : ∀ x ∈ xs, |h x| ≤ b) :
    sliceMean U k (fun S => Real.exp (θ * centeredScore h xs U k S)) ≤
      Real.exp (4*θ^2*b^2* (k : ℝ)*xs.length/((U.card-xs.length : ℕ) : ℝ)) := by
  let qbar := (k : ℝ)/((U.card-xs.length : ℕ) : ℝ)
  have hp : (0 : ℝ) < ((U.card-xs.length : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hsize
  have hc : (k : ℝ) ≤ qbar*((U.card-xs.length : ℕ) : ℝ) := by
    dsimp only [qbar]
    rw [div_mul_cancel₀ _ hp.ne']
  have he := signed_batch_mgf_cap h xs U k hn hs hsize hk b qbar θ hb (by dsimp [qbar]; positivity)
    hc htheta hbound
  apply he.trans
  apply le_of_eq
  congr 1
  dsimp [qbar]
  ring

#print axioms signed_batch_mgf

#print axioms centered_bernoulli_exp_le
#print axioms stepCoefficient_abs_le
#print axioms centeredScore_split
end
end JSP960.CriticalQuery.FixedSample

