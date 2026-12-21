module

public import TrueFourCycleEffectiveDysonPolylog
public import TrueFourCycleEffectivePhysicalWeightedBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix Set
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem effective_matrix_clm_continuous {I : Type*} [Fintype I] [DecidableEq I] :
    Continuous (fun M : Matrix I I ℝ => effectiveMatrixCLM M) := by
  let L : Matrix I I ℝ →ₗ[ℝ] EffectiveEucEnd I :=
    { toFun := fun M=>effectiveMatrixCLM M
      map_add' := fun A B=>map_add _ A B
      map_smul' := fun c A=>map_smul _ c A }
  exact L.continuous_of_finiteDimensional

theorem effective_flat_projection_two_marginals {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] :
    effectiveTwoMarginals (effectiveFlatProjection : EffectiveEucEnd I) 2 := by
  unfold effectiveTwoMarginals
  rw [effective_operator_matrix_clm]
  have hCard : (Fintype.card I : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro i
    norm_num [rowAbs,flatLinkMatrix,hCard,abs_of_nonneg (inv_nonneg.mpr (by positivity : (0:ℝ)≤Fintype.card I))]
  · intro j
    norm_num [columnAbs,flatLinkMatrix,hCard,abs_of_nonneg (inv_nonneg.mpr (by positivity : (0:ℝ)≤Fintype.card I))]

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

theorem effective_weighted_dyson_from_pointwise {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ℝ→Matrix I I ℝ) (hAc : Continuous A) {cap δ n γ a b : ℝ}
    (hcap : 0≤cap) (hδ : 0≤δ)
    (hWtm : ∀ t, effectiveTwoMarginals (effectiveMatrixCLM (I:=I) (A t)) cap)
    (hDisp : ∀ t, ‖effectiveMatrixCLM (I:=I) (A t-flatLinkMatrix)‖≤δ)
    (right : Bool) (hab : a≤b) {J : ℕ} (hJ : 1≤γ*(J:ℝ))
    (hn : 1≤n) (hnI : (Fintype.card I : ℝ)≤n)
    (hPower : (b-a)*δ≤n^(-γ)) (hSmall : (b-a)*δ≤Real.log 2) :
    effectiveTwoMarginals (effectiveOrderedEvolution (A:=EffectiveEucEnd I)
      right a (fun t=>effectiveMatrixCLM (I:=I) (A t)) b) (2*(J:ℝ)*(1+2*(b-a)*(cap+2))^J+2) := by
  let P : EffectiveEucEnd I := effectiveFlatProjection
  let W : ℝ→EffectiveEucEnd I := fun t=>effectiveMatrixCLM (I:=I) (A t)
  let R : ℝ→EffectiveEucEnd I := fun t=>W t-P
  have hWc : Continuous W := (effective_matrix_clm_continuous (I:=I)).comp hAc
  have hRc : Continuous R := hWc.sub continuous_const
  have hWS (t : ℝ) : P+R t = W t := by dsimp [R]; abel
  have hRδ (t : ℝ) : ‖R t‖≤δ := by
    have hChart : R t=effectiveMatrixCLM (I:=I) (A t-flatLinkMatrix) := by
      change effectiveMatrixCLM (I:=I) (A t) - effectiveMatrixCLM (I:=I) flatLinkMatrix = _
      rw [map_sub]
    rw [hChart]
    exact hDisp t
  have hWnorm (t : ℝ) : ‖P+R t‖≤cap := by
    rw [hWS]
    have h := hWtm t
    exact signed_operator_absolute_row_column _ hcap h.1 h.2
  have hPn : effectiveTwoMarginals (-P) 2 :=
    (effective_tm_neg (I:=I) P 2).mpr (effective_flat_projection_two_marginals (I:=I))
  have hRtm (t : ℝ) : effectiveTwoMarginals (R t) (cap+2) := by
    rw [show R t=W t+(-P) from sub_eq_add_neg _ _]
    exact effective_tm_add (I:=I) (W t) (-P) (hWtm t) hPn
  have hh := effective_dyson_marginals_fixed_depth right R hRc hab hcap
    (by linarith) hδ hWnorm (fun t _=>hRtm t) (fun t _=>hRδ t) hJ hn hnI hPower hSmall
  have hEq : (fun t=>P+R t)=W := funext hWS
  rw [hEq] at hh
  exact hh

/-- The actual occupied star contributes its physical codegree cap
and wheel discrepancy to the directed effective propagator. No
operator bound on the full two-endpoint resource graph is substituted. -/
theorem effective_physical_dyson_marginals {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N)
    (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g) [Nonempty (effectivePhysicalSpoke g u)]
    (x y : ℝ→effectivePhysicalSpoke g u → effectivePhysicalSpoke g u → ℝ)
    (hxC : ∀ i j, Continuous (fun t => x t i j))
    (hyC : ∀ i j, Continuous (fun t => y t i j))
    {ε δ n γ a b : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ)
    (hx : ∀ t i j,|x t i j-1|≤ε) (hy : ∀ t i j,|y t i j-1|≤ε)
    (hWheel : ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖
      + 3*ε*(Δ*D⁻¹) ≤ δ)
    (right : Bool) (hab : a≤b) {J : ℕ} (hJ : 1≤γ*(J:ℝ))
    (hn : 1≤n) (hnI : (Fintype.card (effectivePhysicalSpoke g u) : ℝ)≤n)
    (hPower : (b-a)*δ≤n^(-γ)) (hSmall : (b-a)*δ≤Real.log 2) :
    let W := fun t => effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink (effectivePhysicalLink g u D) (x t) (y t))
    let cap := (1+3*ε)*(Δ*D⁻¹)
    effectiveTwoMarginals (effectiveOrderedEvolution (A:=EffectiveEucEnd (effectivePhysicalSpoke g u))
      right a W b) (2*(J:ℝ)*(1+2*(b-a)*(cap+2))^J+2) := by
  let I := effectivePhysicalSpoke g u
  let A : ℝ→Matrix I I ℝ :=
    fun t=>effectiveWeightedLink (effectivePhysicalLink g u D) (x t) (y t)
  have hAc : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_const.mul (hxC i j)).mul (hyC i j)
  let cap := (1+3*ε)*(Δ*D⁻¹)
  have hcap : 0≤cap := by dsimp [cap]; positivity
  apply effective_weighted_dyson_from_pointwise A hAc hcap hδ _ _ right hab hJ hn hnI hPower hSmall
  · intro t
    unfold effectiveTwoMarginals
    rw [effective_operator_matrix_clm]
    have h := effective_physical_weighted_bounds g os hw hpool hsorted hN hΔ D hD u
      (x t) (y t) hε hε₁ (hx t) (hy t)
    exact ⟨h.1,h.2.1⟩
  · intro t
    exact (effective_physical_weighted_bounds g os hw hpool hsorted hN hΔ D hD u
      (x t) (y t) hε hε₁ (hx t) (hy t)).2.2.trans hWheel

#print axioms effective_physical_dyson_marginals
end
end JSP960.TrueFourCycle
