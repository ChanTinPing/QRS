module

public import TrueFourCycleEffectiveSignedPrefixStar
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Matrix Finset
open scoped BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

local instance : ContinuousStar (EffectiveEucEnd I) := ⟨by
  change Continuous (fun x : EffectiveEucEnd I=>star x)
  simp_rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint.continuous⟩

theorem effective_right_remainder_transpose
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (a b : ℝ) (k : ℕ) :
    let E := effectiveOrderedEvolution true a F
    let Ft := fun t=>star (F t)
    let Et := effectiveOrderedEvolution false a Ft
    (effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range k, orderedLinkDyson true a F (fun _=>E a) l b))ᵀ =
    effectiveOperatorMatrix (Et b -
      ∑ l ∈ Finset.range k, orderedLinkDyson false a Ft (fun _=>Et a) l b) := by
  dsimp only
  rw [←effective_operator_matrix_adjoint]
  let L : EffectiveEucEnd I →L[ℝ] EffectiveEucEnd I := (starL' ℝ).toContinuousLinearMap
  change effectiveOperatorMatrix (L (_ - _)) = _
  rw [L.map_sub,map_sum]
  change effectiveOperatorMatrix (star (effectiveOrderedEvolution true a F b) -
      ∑ l ∈ Finset.range k, star (orderedLinkDyson true a F
        (fun _=>effectiveOrderedEvolution true a F a) l b)) = _
  rw [effective_ordered_evolution_star a F hF hC hFb b]
  apply congrArg effectiveOperatorMatrix
  apply congrArg (fun X=>effectiveOrderedEvolution false a (fun t=>star (F t)) b - X)
  apply Finset.sum_congr rfl
  intro l _
  rw [effective_ordered_dyson_star a F _ hF continuous_const l b]
  simp only [effective_ordered_evolution_star a F hF hC hFb a]

theorem effective_signed_prefix_with_left_factor
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (k : ℕ)
    {S a b d P Q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (hP0 : 0≤P) (M H : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (hFlat : ∀ ts : List ℝ, ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (hP : ∀ t∈Icc a b,∀ i,rowAbs (effectiveOperatorMatrix (effectiveOrderedEvolution true a F t)) i≤P)
    (hQ : ∀ i,rowAbs H i≤Q) :
    let E := effectiveOrderedEvolution true a F
    let R := effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson true a F (fun _=>E a) l b)
    (∑ i,∑ j,M i j * |(H*R) i j|) ≤
      (∑ i,∑ j,M i j) * (d*(((b-a)^(k+1)/((k+1).factorial:ℝ))*P)) * Q := by
  let Ft := fun t=>star (F t)
  have hFt : Continuous Ft := continuous_star.comp hF
  have hFtb : ∀ t, ‖Ft t‖≤C := fun t=>by simpa [Ft,ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map] using hFb t
  have hFlatT (ts : List ℝ) (ht : ts.length=k+1) (i j : I) :
      |(ts.map (fun t=>effectiveOperatorMatrix (Ft t))).prod i j|≤d := by
    have hEq : (ts.map (fun t=>effectiveOperatorMatrix (Ft t))).prod =
        ((ts.reverse.map (fun t=>effectiveOperatorMatrix (F t))).prod)ᵀ := by
      rw [Matrix.transpose_list_prod,List.map_map,←List.map_reverse]
      simp [Ft,effective_operator_matrix_adjoint,Function.comp_def]
    rw [hEq]
    exact hFlat ts.reverse (List.length_reverse.trans ht) j i
  have hPT (t) (ht : t∈Icc a b) (j) : columnAbs
      (effectiveOperatorMatrix (effectiveOrderedEvolution false a Ft t)) j≤P := by
    change columnAbs (effectiveOperatorMatrix (effectiveOrderedEvolution false a (fun t=>star (F t)) t)) j≤P
    rw [←effective_ordered_evolution_star a F hF hC hFb t,effective_operator_matrix_adjoint]
    exact hP t ht j
  have h := effective_signed_prefix_with_right_factor Ft hFt hC hFtb k ha hab hb hd hP0 Mᵀ Hᵀ
    (fun i j=>hM j i) hFlatT hPT hQ
  dsimp only at h ⊢
  simp only [Matrix.transpose_apply M] at h
  rw [←show (effectiveOperatorMatrix (effectiveOrderedEvolution true a F b -
      ∑ l ∈ Finset.range (k+1),
        orderedLinkDyson true a F (fun _=>effectiveOrderedEvolution true a F a) l b))ᵀ = _ from
      effective_right_remainder_transpose F hF hC hFb a b (k+1),
    ←Matrix.transpose_mul] at h
  simp only [Matrix.transpose_apply] at h
  rwa [Finset.sum_comm,Finset.sum_comm (f:=fun i j=>M j i)] at h

#print axioms effective_signed_prefix_with_left_factor
end
end JSP960.TrueFourCycle

