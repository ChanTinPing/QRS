module

-- Unverified source: same literal role map for equal and mixed physical forcing.
public import TrueFourCycleNativeMixedForcingWiring
@[expose] public section

/-! The physical equal-time connected correction is symmetric in the
three roots. The *effective* half-brace representation need not be
symmetric term by term; its chosen output order is left untouched. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.Catalog MeasureTheory
open scoped BigOperators
noncomputable section

theorem raw_root_triple_connected_perm {d : ℕ} (μ : Measure ℝ)
    (F : Fin 3→(Fin d→ℝ)→ℝ) (ρ : Equiv.Perm (Fin 3)) :
    rootTripleConnected μ (F (ρ 0)) (F (ρ 1)) (F (ρ 2)) =
      rootTripleConnected μ (F 0) (F 1) (F 2) := by
  have hP (x : Fin d→ℝ) :
      F (ρ 0) x*F (ρ 1) x*F (ρ 2) x=F 0 x*F 1 x*F 2 x := by
    have h := Equiv.prod_comp ρ (fun i=>F i x)
    simpa only [Fin.prod_univ_three,mul_assoc] using h
  have hMean : rootMean μ (F (ρ 0))*rootMean μ (F (ρ 1))*rootMean μ (F (ρ 2)) =
      rootMean μ (F 0)*rootMean μ (F 1)*rootMean μ (F 2) := by
    have h := Equiv.prod_comp ρ (fun i=>rootMean μ (F i))
    simpa only [Fin.prod_univ_three,mul_assoc] using h
  unfold rootTripleConnected
  rw [funext hP,hMean]

theorem native_actual_equal_forcing_is_connected_same_order
    (n : ℕ) (T : Offer) (ρ : Equiv.Perm (Fin 3)) (s : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeActualEqualTimeForcing n T s h =
      nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (fun _=>s) h := by
  classical
  rw [native_actual_equal_time_forcing_is_connected]
  unfold nativeDisabledConnectedAtPrefix
  dsimp only
  split
  · let G := host (physicalCompleteGraph n) h
    let S := seedDisabledCatalog (physicalCompleteOffers n) G T
    let phys := (Fintype.equivFin (OfferType S)).symm
    let F (i : Fin 3) := physicalRootFunction phys G (nativeOrderedTriangleRoot T i).val s
    change rootTripleConnected clockMeasure (F 0) (F 1) (F 2) =
      rootTripleConnected clockMeasure (F (ρ 0)) (F (ρ 1)) (F (ρ 2))
    exact (raw_root_triple_connected_perm clockMeasure F ρ).symm
  · rfl

#print axioms native_actual_equal_forcing_is_connected_same_order
end
end JSP960.TrueFourCycle
