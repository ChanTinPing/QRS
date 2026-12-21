module

public import TrueFourCycleEffectiveSignedPrefixDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 4100000 in
theorem effective_signed_left_tail_difference_with_factor
    (W W₀ : ℝ→EffectiveEucEnd I) (hW : Continuous W) (hW₀ : Continuous W₀)
    {C : ℝ} (hC : 0≤C) (hCap : ∀ t,‖W t‖≤C) (hCap₀ : ∀ t,‖W₀ t‖≤C) (k : ℕ)
    {S a b d κ p q Q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (hκ : 0≤κ) (hp : 0≤p) (hq : 0≤q)
    (M H : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (hQ : ∀ j,columnAbs H j≤Q)
    (hFlat : ∀ z : Fin (k+1)→ℝ, EffectiveOrderedMarkWindow z (k+1) a b →
      ∀ i j,|effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤d)
    (hFlatDiff : ∀ z : Fin (k+1)→ℝ, EffectiveOrderedMarkWindow z (k+1) a b →
      ∀ i j,|effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (k+1) z i j-
        effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤κ*d)
    (hSuf : ∀ t∈Set.Icc a b,∀ j,columnAbs (effectiveArmTotal W false a t) j≤p)
    (hSufDiff : ∀ t∈Set.Icc a b,∀ j,
      columnAbs (effectiveArmTotal W false a t-effectiveArmTotal W₀ false a t) j≤q) :
    effectiveOccupiedAbs M ((effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b)*H)≤
      (∑ i,∑ j,M i j)*(d*((b-a)^(k+1)/((k+1).factorial:ℝ))*(κ*p+q)*Q) := by
  let R := effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b
  let z := d*((b-a)^(k+1)/((k+1).factorial:ℝ))*(κ*p+q)
  have hz : 0≤z := by
    have hBA : 0≤b-a := sub_nonneg.mpr hab
    unfold z
    positivity
  have hEntry (i j : I) : |R i j|≤z := by
    let m : Matrix I I ℝ := fun x y=>if x=i then if y=j then 1 else 0 else 0
    have hnon (x y : I) : 0 ≤ (m x y) := by
      change (0:ℝ) ≤ (if x=i then if y=j then 1 else 0 else 0)
      split_ifs <;> norm_num
    have J := effective_signed_left_tail_occupied_difference W W₀ hW hW₀ hC hCap hCap₀ k
      ha hab hb hd hκ m hnon hFlat hFlatDiff hSuf hSufDiff
    unfold effectiveOccupiedAbs at J
    simpa [m,R,z,ite_mul,Finset.sum_ite_eq',eq_comm] using J
  exact effective_occupied_closure_after_flat M R H hz hM hEntry hQ

#print axioms effective_signed_left_tail_difference_with_factor
end
end JSP960.TrueFourCycle
