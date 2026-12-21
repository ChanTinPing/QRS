module

public import ZigzagHighPairMarkAsymptotic
public import ZigzagSparseRate
@[expose] public section

/-! The large-coincidence bound from the actual mark integral,
before summation against the top-extraction tail. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem highMark_coarse_algebra {x k b : ℕ} (hx : 0 < x) (hk : 0 < k) (hb : 0 < b)
    (P Q : Finset (Finset (Fin x))) (pd : (P : Set (Finset (Fin x))).PairwiseDisjoint id)
    (ps : P.card = k) (size : ∀ U ∈ P ∪ Q, U.card = b) :
    let S := topPoissonMean x k b
    let β := topTilt x k b
    let s := actualMarkMean x k b
    highMarkLeading P Q k b + (β^2+2*s*β*b-2*β^2*b)*((P ∩ Q).card:ℝ) ≤ S+3*(x:ℝ)*β^2 := by
  intro S β s
  have sc : S = β*k := by unfold β topTilt; rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  have Sn : 0 ≤ S := by unfold S topPoissonMean; positivity
  have βn : 0 ≤ β := by unfold β topTilt; positivity [Sn]
  have sb : s ≤ β := actualMarkMean_le pd ps (fun D hd => size D (mem_union_left _ hd)) hx hk
  have jk : ((P ∩ Q).card:ℝ) ≤ k := by rw [← ps]; exact_mod_cast card_le_card inter_subset_left
  have jx : ((P ∩ Q).card:ℝ) ≤ x := jk.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ hb).trans
    (highMark_partition_size pd ps (fun D hd => size D (mem_union_left _ hd)))))
  have D : ((topVertices P ∩ topVertices Q).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_univ (topVertices P ∩ topVertices Q)).trans_eq (Fintype.card_fin x)
  have B : β^2+2*s*β*b-2*β^2*b ≤ β^2 := by
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sb (show (0:ℝ) ≤ 2 by norm_num)) βn) (Nat.cast_nonneg (α:=ℝ) b)
    nlinarith only [e]
  unfold highMarkLeading
  change -S+2*β*(P ∩ Q).card-β*S+2*β^2*(topVertices P ∩ topVertices Q).card-
    (5/2:ℝ)*((b:ℝ)^2*S^2/x)+(β^2+2*s*β*b-2*β^2*b)*(P ∩ Q).card ≤ _
  have ji := mul_le_mul_of_nonneg_left jk (show 0 ≤ 2*β by positivity)
  have dj := mul_le_mul_of_nonneg_left D (show 0 ≤ 2*β^2 by positivity)
  have bj := mul_le_mul_of_nonneg_right B (Nat.cast_nonneg (α:=ℝ) (P ∩ Q).card)
  have xx := mul_le_mul_of_nonneg_left jx (sq_nonneg β)
  have βS : 0 ≤ β*S := mul_nonneg βn Sn
  have bS : 0 ≤ (5/2:ℝ)*((b:ℝ)^2*S^2/x) := by positivity
  nlinarith only [sc,ji,dj,bj,xx,βS,bS]

theorem highPairMarkRatio_coarse_window {u x k b : ℕ → ℕ} {δ ε : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hbig : ∀ᶠ i in atTop, 2 ≤ b i)
    (hk : OrderAt u (fun i => (k i:ℝ)) 1)
    (hβ : OrderAt u (fun i => topTilt (x i) (k i) (b i)) (-δ))
    (phase : 1/3 < δ) (hδ : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P Q : Finset (Finset (Fin (x i))),
      (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (Q : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      P.card = k i → Q.card = k i → 0 < k i → (∀ U ∈ P ∪ Q, U.card = b i) →
      log (highPairMarkRatio (P ∪ Q) (k i) (b i)) ≤ (1+ε)*topPoissonMean (x i) (k i) (b i) := by
  let β i := topTilt (x i) (k i) (b i)
  let S i := topPoissonMean (x i) (k i) (b i)
  have sk : OrderAt u S (1-δ) := by
    have e := hβ.mul hk
    rw [show -δ+1 = 1-δ by ring] at e
    apply e.cong
    filter_upwards [hk.pos] with i kp
    unfold topTilt S
    exact div_mul_cancel₀ _ kp.ne'
  have G := (OrderAt.fixed hu (by norm_num : (0:ℝ)<3)).mul (hx.mul (hβ.nat 2))
  have compare := ((OrderAt.fixed hu zero_lt_one).add G hu).smaller
    ((OrderAt.fixed hu ep).mul sk) hu (by
      simp only [zero_add,Nat.cast_ofNat]
      exact max_lt (by linarith) (by linarith))
  filter_upwards [hx.pos,hbig,compare,highPairMarkRatio_expansion_window hu hx hb hbig hβ phase zero_lt_one] with
    i xp hb' ha expansion P Q pd qd ps qs kp size
  have h := (le_abs_self _).trans (expansion P Q pd qd ps qs kp size)
  have e := highMark_coarse_algebra (by exact_mod_cast xp) kp (by omega) P Q pd ps size
  change 1+3*((x i:ℝ)*(β i)^2) < ε*S i at ha
  dsimp only at h e
  linarith only [h,e,ha]

end Response.Zigzag.Replica.FibreRepair
