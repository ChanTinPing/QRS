module

public import CriticalQueryActualLateNativeCyclicFrozenChart
public import CriticalQueryTrueResidualForestActualCanonicalDirected
@[expose] public section

/-! Measure-preserving disintegration of a literal cyclic key refined by
all its frozen label assignments. Uses exactly the paper's physical
hole (U\\N[\mathrm{pins}]) and uniform labelled forests there. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeCyclicFrozenResidue (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (r : ℕ) (K : Finset ℕ) (e₀ : Fin r↪↥U) : Finset V :=
  let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
  residualClosedHole G U ((univ : Finset ↥C.1).image (fun x=>(e₀ x.val).val))

set_option maxHeartbeats 2200000 in
def nativeCyclicFrozenAcyclicEquiv
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (r : ℕ) (K : Finset ℕ) (e₀ : Fin r↪↥U) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    { e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e } ≃
      ForestPhysicalRetained (V:=nativeForestPositions r C)
        (nativeCyclicFrozenResidue G U r K e₀) G (fun A=>A.IsAcyclic) := by
  classical
  intro C
  let X := nativeForestPositions r C
  let Y := ↥C.1
  let D := nativeCycleSplit r C
  let p : Y→V := fun y=>(e₀ y.val).val
  let Z := { f : X⊕Y→V // (∀ i,f i∈U) ∧ Function.Injective f ∧
    (∀ y,f (.inr y)=p y) ∧ (∀ x y,¬G.Adj (f (.inl x)) (f (.inr y))) ∧
    (G.comap (f ∘ Sum.inl)).IsAcyclic }
  have hp : Function.Injective p := fun x y h=>Subtype.ext (e₀.injective (Subtype.ext h))
  let q₁ : { e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e } ≃ Z := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e
      let f : X⊕Y→V := Subtype.val ∘ e.val ∘ D
      have he := (native_injection_frozen_acyclic_event_iff G U r K e₀ e.val).mp e.property
      exact ⟨f,fun i=>(e.val (D i)).property,
        Subtype.val_injective.comp (e.val.injective.comp D.injective),he.1,he.2.1,he.2.2⟩
    · intro f
      let g : Fin r↪↥U := ⟨fun i=>⟨f.val (D.symm i),f.property.1 _⟩,
        fun x y h=>D.symm.injective (f.property.2.1 (congrArg Subtype.val h))⟩
      have hf (a : X) : (g a.val).val=f.val (.inl a) := by
        change f.val (D.symm (D (.inl a)))=_
        rw [D.symm_apply_apply]
      have hg (b : Y) : (g b.val).val=f.val (.inr b) := by
        change f.val (D.symm (D (.inr b)))=_
        rw [D.symm_apply_apply]
      have hF :
          (fun a : X=>(g a.val).val)=f.val ∘ Sum.inl := funext hf
      refine ⟨g,(native_injection_frozen_acyclic_event_iff G U r K e₀ g).mpr ?_⟩
      exact ⟨fun y=>(hg y).trans (f.property.2.2.1 y),fun x y=>by
        rw [hf x,hg y]; exact f.property.2.2.2.1 x y,
        by change (G.comap (fun a : X=>(g a.val).val)).IsAcyclic
           rw [hF]
           exact f.property.2.2.2.2⟩
    · intro e
      apply Subtype.ext
      apply Function.Embedding.ext
      intro x
      apply Subtype.ext
      change (e.val (D (D.symm x))).val=(e.val x).val
      rw [D.apply_symm_apply]
    · intro f
      apply Subtype.ext
      funext x
      change f.val (D.symm (D x))=f.val x
      rw [D.symm_apply_apply]
  exact q₁.trans (forest_frozen_labeling_equiv U G p (fun y=>(e₀ y.val).property) hp (fun A=>A.IsAcyclic))

omit [Fintype V] in
theorem native_cyclic_frozen_equiv_values
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    (e₀ : Fin r↪↥U) (e : { e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e })
    (x : nativeForestPositions r (nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀))) :
    (nativeCyclicFrozenAcyclicEquiv G U r K e₀ e).val x=(e.val x.val).val := rfl

set_option maxHeartbeats 3200000 in
theorem native_cyclic_frozen_conditional_directed
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (e₀ : Fin r↪↥U)
    (hA : 0<eventProb (uniformFinite (Fin r↪↥U)) (NativeCyclicPinnedAcyclic G U r K e₀))
    (h0 : NativeCyclicPinnedAcyclic G U r K e₀ e₀) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    let X := nativeForestPositions r C
    let R := nativeCyclicFrozenResidue G U r K e₀
    let Y := ForestPhysicalRetained (V:=X) R G (fun A=>A.IsAcyclic)
    letI : Fintype Y := Fintype.ofFinite Y
    letI : Nonempty Y := ⟨nativeCyclicFrozenAcyclicEquiv G U r K e₀ ⟨e₀,h0⟩⟩
    let P := nativeConditionalFiniteLaw (uniformFinite (Fin r↪↥U))
      (NativeCyclicPinnedAcyclic G U r K e₀) hA
    mapLaw P (fun e=>nativeMaskedForestRead r C (nativeInjectionPairs G U r e))=
      mapLaw (uniformFinite Y)
        (fun f=>forestCanonicalDirected (forestCanonicalRetainedDecode R G f)) := by
  classical
  intro C X R Y P
  let : Fintype Y := Fintype.ofFinite Y
  let : Nonempty Y := ⟨nativeCyclicFrozenAcyclicEquiv G U r K e₀ ⟨e₀,h0⟩⟩
  let T := { e : Fin r↪↥U // NativeCyclicPinnedAcyclic G U r K e₀ e }
  let : Fintype T := Fintype.ofFinite T
  let : Nonempty T := ⟨⟨e₀,h0⟩⟩
  let e := nativeCyclicFrozenAcyclicEquiv G U r K e₀
  let g := fun y : Y=>forestCanonicalDirected (forestCanonicalRetainedDecode R G y)
  have he (f : T) :
      g (e f)=nativeMaskedForestRead r C (nativeInjectionPairs G U r f.val) := by
    unfold g
    rw [forest_canonical_directed_decode]
    ext p
    simp only [e,nativeMaskedForestRead,mem_filter,mem_univ,true_and,native_injection_pair_mem_iff_adj,
      native_cyclic_frozen_equiv_values]
    exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans
      (and_iff_right (Finset.mem_univ _))
  have hU : mapLaw (uniformFinite T) e=uniformFinite Y :=
    forest_uniform_law_through_equiv e
  apply finite_law_eq_of_path_means
  intro u
  rw [pathMean_mapLaw,pathMean_mapLaw]
  have ha : pathMean P (fun w=>u (nativeMaskedForestRead r C (nativeInjectionPairs G U r w)))=
      pathMean (uniformFinite T) (fun w=>u (nativeMaskedForestRead r C (nativeInjectionPairs G U r w.val))) :=
    finite_uniform_given_event_is_uniform_fibre _ hA _
  change pathMean P (fun w=>u (nativeMaskedForestRead r C (nativeInjectionPairs G U r w)))=
    pathMean (uniformFinite Y) (fun y=>u (g y))
  rw [ha,←hU,pathMean_mapLaw]
  apply congrArg (pathMean (uniformFinite T))
  funext w
  exact congrArg u (he w).symm

#print axioms native_cyclic_frozen_conditional_directed
end
end JSP960.CriticalQuery.FixedSample

