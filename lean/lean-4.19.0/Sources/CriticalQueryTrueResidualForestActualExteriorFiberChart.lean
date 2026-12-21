module

public import CriticalQueryTrueResidualForestActualEditRegion
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X A Q : Type*} [Fintype V] [Fintype Q] [DecidableEq E] [DecidableEq X]

/-- Actual labeled samples in a true hole with the requested readout restriction. -/
def ForestPhysicalRetained (R : Finset X) (G : SimpleGraph X) (keep : SimpleGraph V→Prop) :=
  { f : V→X // (∀ i,f i∈R) ∧ Function.Injective f ∧ keep (G.comap f) }

omit [DecidableEq E] [DecidableEq X] in
theorem forest_edit_exterior_eq_iff (a b : E→V) (S T : Finset E) (f g : V→X) :
    forestEditExterior a b S T f=forestEditExterior a b S T g ↔
      ∀ v,v∉forestEditRegion a b S T→f v=g v := by
  constructor
  · intro h v hv
    have hh := congrFun h v
    simpa [forestEditExterior,hv] using hh
  · intro h
    funext v
    by_cases hv : v∈forestEditRegion a b S T
    · simp [forestEditExterior,hv]
    · simp [forestEditExterior,hv,h v hv]

/-- Reindex the actual sample's exact exterior fiber. The kept restriction
cancels because the candidate determines the whole labeled graph. -/
def forest_physical_exterior_fiber_chart
    (R : Finset X) (G : SimpleGraph X) (keep : SimpleGraph V→Prop)
    (decode : ForestPhysicalRetained R G keep→A) (graphs : A→SimpleGraph V)
    (hDecode : ∀ f x,decode f=x ↔ G.comap f.val=graphs x)
    (x : A) (hx : keep (graphs x))
    (a b : E→V) (S T : Finset E) (g : V→X) (t : ForestShape)
    (chart : (ForestPosition t⊕Q) ≃ V)
    (hchart : ∀ v, v∉forestEditRegion a b S T ↔ ∃ j : Q,chart (.inr j)=v) :
    { f : ForestPhysicalRetained R G keep // decode f=x ∧
      forestEditExterior a b S T f.val=forestEditExterior a b S T g } ≃
    { f : ForestPosition t⊕Q→X //
      ForestExactAssign R G ((graphs x).comap chart) f ∧
      ∀ j,f (.inr j)=g (chart (.inr j)) } where
  toFun f := ⟨f.val.val ∘ chart,by
    have hAdj := (hDecode f.val x).mp f.property.1
    have hExt := (forest_edit_exterior_eq_iff a b S T f.val.val g).mp f.property.2
    refine ⟨⟨fun i=>f.val.property.1 _,f.val.property.2.1.comp chart.injective,?_⟩,?_⟩
    · intro i j
      exact Iff.of_eq (congrArg (fun H : SimpleGraph V=>H.Adj (chart i) (chart j)) hAdj)
    · intro j
      exact hExt _ ((hchart _).mpr ⟨j,rfl⟩)⟩
  invFun f := by
    let g' := f.val ∘ chart.symm
    have hAdj : G.comap g'=graphs x := by
      ext i j
      have h := f.property.1.2.2 (chart.symm i) (chart.symm j)
      simpa [g',SimpleGraph.comap] using h
    let W : ForestPhysicalRetained R G keep :=
      ⟨g',fun i=>f.property.1.1 _,f.property.1.2.1.comp chart.symm.injective,hAdj.symm ▸ hx⟩
    refine ⟨W,(hDecode W x).mpr hAdj,?_⟩
    apply (forest_edit_exterior_eq_iff a b S T W.val g).mpr
    intro i hi
    obtain ⟨j,rfl⟩ := (hchart i).mp hi
    change g' (chart (.inr j))=g (chart (.inr j))
    simpa [g'] using f.property.2 j
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change f.val.val (chart (chart.symm i))=f.val.val i
    rw [chart.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext
    funext i
    change f.val (chart.symm (chart i))=f.val i
    rw [chart.symm_apply_apply]

end
end JSP960.CriticalQuery.Predictable

