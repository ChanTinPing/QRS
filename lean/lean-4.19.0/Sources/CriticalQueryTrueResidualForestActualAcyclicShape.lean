module

public import CriticalQueryTrueResidualForestActualShapeLeaf
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
universe u
variable {V : Type u}

def forestOneVertexEquiv (v : V) : Unit ≃ {x : V // x=v} where
  toFun _ := ⟨v,rfl⟩
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv x := Subtype.ext x.property.symm

def forestLeafWholeEquiv (v : V) (t : ForestShape) (e : ForestPosition t ≃ {x : V // x≠v}) :
    Unit⊕ForestPosition t ≃ V :=
  (Equiv.sumCongr (forestOneVertexEquiv v) e).trans (Equiv.sumCompl (·=v))

theorem forest_shape_extend_physical (G : SimpleGraph V) (v : V)
    (hv : ∀ x y,G.Adj v x→G.Adj v y→x=y)
    (t : ForestShape) (e : ForestPosition t ≃ {x : V // x≠v})
    (ht : ∀ i j,forestPosAdj t i j ↔ G.Adj (e i).val (e j).val) :
    ∃ (u : ForestShape) (f : ForestPosition u ≃ V),
      ∀ i j,forestPosAdj u i j ↔ G.Adj (f i) (f j) := by
  classical
  let W := forestLeafWholeEquiv v t e
  have f (u : ForestShape) (a : Unit⊕ForestPosition t ≃ ForestPosition u)
      (hOld : ∀ i j,forestPosAdj u (a (.inr i)) (a (.inr j)) ↔ forestPosAdj t i j)
      (hNew : ∀ i,forestPosAdj u (a (.inl ())) (a (.inr i)) ↔ G.Adj v (e i).val) :
      ∀ i j,forestPosAdj u i j ↔ G.Adj ((a.symm.trans W) i) ((a.symm.trans W) j) := by
    intro i j
    obtain ⟨i,rfl⟩:=a.surjective i
    obtain ⟨j,rfl⟩:=a.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j
    · exact iff_of_false (forest_pos_loopless u _) (G.loopless.irrefl _)
    · exact hNew _
    · exact (forest_position_adj_symm u _ _).trans ((hNew _).trans ⟨fun h=>h.symm,fun h=>h.symm⟩)
    · exact (hOld _ _).trans (ht _ _)
  by_cases h : ∃ x,G.Adj v x
  · obtain ⟨x,hx⟩:=h
    let p := e.symm ⟨x,hx.ne.symm⟩
    have hp : (e p).val=x := by simp [p]
    obtain ⟨u,a,hA,hN,_,_⟩:=forest_shape_attach_leaf t p
    refine ⟨u,a.symm.trans W,f u a hA (fun i=>(hN i).trans ?_)⟩
    constructor
    · rintro rfl
      rwa [hp]
    · intro hi
      apply e.injective
      apply Subtype.ext
      rw [hp]
      exact hv _ _ hi hx
  · let a := forestIsolatedEquiv t
    exact ⟨.cons .nil t,a.symm.trans W,f _ a (fun _ _=>Iff.rfl)
      (fun i=>iff_of_false not_false (fun h'=>h ⟨(e i).val,h'⟩))⟩

/-- Complete ordered-forest charts for every finite actual acyclic graph. -/
theorem forest_acyclic_exists_shape [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ (u : ForestShape) (f : ForestPosition u ≃ V),
      ∀ i j,forestPosAdj u i j ↔ G.Adj (f i) (f j) := by
  classical
  have I (n : ℕ) (U : Type u) [Fintype U] (hN : Fintype.card U=n)
      (A : SimpleGraph U) (hA : A.IsAcyclic) :
      ∃ (t : ForestShape) (e : ForestPosition t ≃ U),∀ i j,forestPosAdj t i j↔A.Adj (e i) (e j) := by
    induction n using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      by_cases h0 : n=0
      · rw [h0] at hN
        let : IsEmpty U := Fintype.card_eq_zero_iff.mp hN
        let : IsEmpty (ForestPosition .nil) := ⟨fun i=>nomatch i⟩
        exact ⟨.nil,Equiv.equivOfIsEmpty _ _,fun i=>nomatch i⟩
      · have : Nonempty U := Fintype.card_pos_iff.mp (hN.symm ▸ Nat.pos_of_ne_zero h0)
        obtain ⟨v,hv⟩:=forest_finite_has_leaf A hA
        let Y := {x : U // x≠v}
        let B := A.induce {x | x≠v}
        have hlt : Fintype.card Y<n := by
          have he := Fintype.card_subtype_compl (fun x : U=>x=v)
          have hOne : Fintype.card {x : U // x=v}=1 :=
            (Fintype.card_congr (forestOneVertexEquiv v)).symm.trans Fintype.card_unit
          change Fintype.card Y=Fintype.card U-Fintype.card {x : U // x=v} at he
          rw [he,hOne,hN]
          omega
        let φ : B →g A := ⟨Subtype.val,fun h=>h⟩
        have hB : B.IsAcyclic := fun _ w cyc=>hA (w.map φ) (cyc.map Subtype.val_injective)
        obtain ⟨t,e,ht⟩:=ih (Fintype.card Y) hlt Y rfl B hB
        exact forest_shape_extend_physical A v hv t e ht
  exact I _ V rfl G hG

end
end JSP960.CriticalQuery.Predictable

