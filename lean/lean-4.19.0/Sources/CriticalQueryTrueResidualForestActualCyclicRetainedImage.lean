module

public import CriticalQueryActualLateNativeCyclicFrozenKey
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeCyclicInjectionRange (U : Finset V) (r : ℕ) (e : Fin r↪↥U) : Finset V :=
  (univ : Finset (Fin r)).image (fun i=>(e i).val)

def nativeCyclicFrozenPins (U : Finset V) (r : ℕ) (C : NativeLabelledCycleBlock r)
    (e : Fin r↪↥U) : Finset V :=
  (univ : Finset ↥C.1).image (fun i=>(e i.val).val)

omit [Fintype V] in
theorem native_cyclic_frozen_retained_range
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    (e₀ : Fin r↪↥U) (e : {e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e}) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    let X := nativeForestPositions r C
    let g := nativeCyclicFrozenAcyclicEquiv G U r K e₀ e
    nativeCyclicFrozenPins U r C e₀ ∪ (univ : Finset X).image g.val =
      nativeCyclicInjectionRange U r e.val := by
  classical
  intro C X g
  have hp (i : ↥C.1) : (e.val i.val).val=(e₀ i.val).val := e.property.2.1 i
  ext x
  simp only [nativeCyclicFrozenPins,nativeCyclicInjectionRange,mem_union,mem_image,
    mem_univ,true_and]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨i.val,(hp i).trans hi⟩
    · exact ⟨i.val,(native_cyclic_frozen_equiv_values G U r K e₀ e i).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    by_cases hc : i∈C.1
    · exact Or.inl ⟨⟨i,hc⟩,(hp ⟨i,hc⟩).symm.trans hi⟩
    · exact Or.inr ⟨⟨i,hc⟩,(native_cyclic_frozen_equiv_values G U r K e₀ e ⟨i,hc⟩).trans hi⟩

#print axioms native_cyclic_frozen_retained_range
end
end JSP960.CriticalQuery.FixedSample
