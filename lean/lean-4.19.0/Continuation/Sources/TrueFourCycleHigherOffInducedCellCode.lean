module

public import TrueFourCycleHigherOffNativeNumeratorAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Finset
open scoped Classical
noncomputable section

def higherOffSixEdges {n : ℕ} (v : HigherOffTuple n) : Fin 6→Edge :=
  let a := v.1.val
  let b := v.2.1.val
  let c := v.2.2.1.val
  let d := v.2.2.2.val
  ![edge a b,edge a c,edge a d,edge b c,edge b d,edge c d]

def higherOffSeen {n : ℕ} (v : HigherOffTuple n) : Finset ℕ :=
  {v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val}

def higherOffNativeCell {n : ℕ} (G : Graph) (v : HigherOffTuple n) : Finset (Fin 6) :=
  Finset.univ.filter (fun i=>higherOffSixEdges v i∈G.toFinset)

theorem higher_off_induced_cell_exact {n : ℕ} (G : Graph) (v : HigherOffTuple n)
    (hCanon : Canonical G) :
    (higherOffNativeCell G v).image (higherOffSixEdges v) =
      within (higherOffSeen v) G.toFinset := by
  have hEnds (x y : ℕ) (hx : x∈higherOffSeen v) (hy : y∈higherOffSeen v) :
      (edge x y).1∈higherOffSeen v ∧ (edge x y).2∈higherOffSeen v := by
    rcases le_total x y with h|h
    · rw [edge_of_le h]; exact ⟨hx,hy⟩
    · rw [edge_comm,edge_of_le h]; exact ⟨hy,hx⟩
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    have hG := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨hG,?_⟩
    fin_cases j <;> apply hEnds <;> simp [higherOffSeen,higherOffSixEdges]
  · intro he
    obtain ⟨hG,hx,hy⟩ := Finset.mem_filter.mp he
    have hOrd := hCanon e (List.mem_toFinset.mp hG)
    have hEq : edge e.1 e.2=e := by rw [edge_of_le hOrd.le]
    have hSelect : ∃ j : Fin 6,higherOffSixEdges v j=e := by
      change e.1∈({v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val}:Finset ℕ) at hx
      change e.2∈({v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val}:Finset ℕ) at hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with ha|hb|hc|hd <;> rcases hy with ha'|hb'|hc'|hd'
      all_goals
        first | omega | skip
      all_goals
        first | rw [ha] at hEq | rw [hb] at hEq | rw [hc] at hEq | rw [hd] at hEq
        first | rw [ha'] at hEq | rw [hb'] at hEq | rw [hc'] at hEq | rw [hd'] at hEq
        first
        | (refine ⟨0,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
        | (refine ⟨1,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
        | (refine ⟨2,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
        | (refine ⟨3,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
        | (refine ⟨4,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
        | (refine ⟨5,?_⟩; first | simpa [higherOffSixEdges] using hEq | simpa [higherOffSixEdges,edge_comm] using hEq)
    obtain ⟨j,hj⟩ := hSelect
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ hG⟩,hj⟩

#print axioms higher_off_induced_cell_exact
end
end JSP960.TrueFourCycle
