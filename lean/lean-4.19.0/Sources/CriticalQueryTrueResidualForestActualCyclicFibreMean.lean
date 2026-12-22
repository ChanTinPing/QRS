module

public import CriticalQueryTrueResidualForestActualCyclicRetainedImage
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1600000 in
theorem native_cyclic_fine_fibre_range_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (e₀ : Fin r↪↥U) (h0 : (nativeCyclicFineInjectionKey G U r K e₀).2.2=true)
    (score : Finset V→ℝ) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    let X := nativeForestPositions r C
    let R := nativeCyclicFrozenResidue G U r K e₀
    let Y := ForestPhysicalRetained (V:=X) R G (fun A=>A.IsAcyclic)
    ∀ [Fintype Y] [Nonempty Y],
    let P := uniformFinite (Fin r↪↥U)
    let key := nativeCyclicFineInjectionKey G U r K
    pathMean (nativeFiniteKeyFibre P key (key e₀)) (fun e=>score (nativeCyclicInjectionRange U r e)) =
      pathMean (uniformFinite Y) (fun f=>score (nativeCyclicFrozenPins U r C e₀∪
        (univ : Finset X).image f.val)) := by
  classical
  intro C X R Y _ _ P key
  have hu : 0<P.mass e₀ := by unfold P uniformFinite; positivity
  have h : NativeCyclicPinnedAcyclic G U r K e₀ e₀ := native_cyclic_good_fine_self G U r K e₀ h0
  have hB : 0<eventProb P (fun e=>key e=key e₀) :=
    eventProb_of_positive_atom _ _ _ rfl hu
  have hA : 0<eventProb P (NativeCyclicPinnedAcyclic G U r K e₀) :=
    eventProb_of_positive_atom _ _ _ h hu
  unfold nativeFiniteKeyFibre
  rw [dite_eq_left hB]
  rw [native_cyclic_conditional_event_coincide P (fun e=>key e=key e₀)
    (NativeCyclicPinnedAcyclic G U r K e₀) hB hA
    (fun e=>native_cyclic_good_fine_fibre_iff G U r K e₀ e h0)]
  let T := {e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e}
  let : Fintype T := Fintype.ofFinite T
  let : Nonempty T := ⟨⟨e₀,h⟩⟩
  rw [finite_uniform_given_event_is_uniform_fibre _ hA]
  let E := nativeCyclicFrozenAcyclicEquiv G U r K e₀
  have hLaw : mapLaw (uniformFinite T) E=uniformFinite Y := forest_uniform_law_through_equiv E
  rw [←hLaw,pathMean_mapLaw]
  apply congrArg (pathMean (uniformFinite T))
  funext e
  exact congrArg score (native_cyclic_frozen_retained_range G U r K e₀ e).symm

#print axioms native_cyclic_fine_fibre_range_mean
end
end JSP960.CriticalQuery.FixedSample
