module

public import TrueFourCycleBackwardTraceMarks
public import TrueFourCycleForwardEnumeration
@[expose] public section

/-! A real backward discrepancy witness yields a chain of genuine
neighboring physical triangles. After dropping its one pivotal tail,
the common priorities are strictly decreasing. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem paired_path_drop_pivot_order
    {O T V : Type*} [LinearOrder V]
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (l r : O→V) (t : V) (roster path : List O)
    (h : PairedPivotPath children kind pivot k l r t roster path) :
    let L := path.filter (fun o => decide (kind o≠pivot))
    L.length≤k ∧ L.Pairwise (fun a b => l b<l a) ∧
    (∀ o∈L,l o=r o ∧ l o<t) ∧
    ∃ endMark,kind endMark=pivot ∧ path=L++[endMark] := by
  induction k generalizing l r t roster path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨_,hT,_,_,_,_,hR⟩ := h
      rcases hR with ⟨hp,rfl⟩|⟨hp,hClock,_,hPath⟩
      · intro L
        have hE : L=[] := by simp [L,hp]
        simp [hE,hp]
      · let K := path.filter (fun o => decide (kind o≠pivot))
        obtain ⟨hL,hO,hBelow,z,hZ,hEq⟩ := ih r l (r a) (children a) path hPath
        intro L
        have hE : L=a::K := by simp [L,K,hp]
        have hA : l a<t := hClock.trans_lt hT
        rw [hE]
        refine ⟨Nat.succ_le_succ hL,?_,?_,z,hZ,?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,hO.imp_of_mem ?_⟩
          · intro o ho
            exact (hBelow o ho).1.symm.trans_lt ((hBelow o ho).2.trans_le hClock.symm.le)
          · intro o p ho hp h
            simpa only [(hBelow o ho).1,(hBelow p hp).1] using h
        · intro o ho
          rcases List.mem_cons.mp ho with rfl|ho
          · exact ⟨hClock,hA⟩
          · exact ⟨(hBelow o ho).1.symm,((hBelow o ho).1.symm.trans_lt (hBelow o ho).2).trans hT⟩
        · exact congrArg (List.cons a) hEq

theorem paired_path_nil_false {O T V : Type*} [LinearOrder V]
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (l r : O→V) (t : V) (roster : List O) :
    ¬PairedPivotPath children kind pivot k l r t roster [] := by cases k <;> exact not_false

theorem paired_path_head_mem {O T V : Type*} [LinearOrder V]
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (l r : O→V) (t : V) (roster : List O) (a : O) (path : List O)
    (h : PairedPivotPath children kind pivot k l r t roster (a::path)) : a∈roster := by
  cases k with
  | zero => exact h.elim
  | succ k => exact h.1

theorem paired_path_physical_neighbor_chain
    {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (pivot : Offer) (k : ℕ)
    (l r : O→V) (t : V) (c : C) (path : List O)
    (h : PairedPivotPath (P.catalog ∘ P.next) P.kind pivot k l r t (P.catalog c) path) :
    (path.map P.kind).IsChain (fun a b => ¬Disjoint (faceEdges a) (faceEdges b)) ∧
    (∀ o∈path,P.kind o∈os) := by
  induction k generalizing l r t c path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨ha,_,_,_,_,_,hR⟩ := h
      rcases hR with ⟨_,rfl⟩|⟨_,_,_,hS⟩
      · exact ⟨by simp,fun o ho => (List.mem_singleton.mp ho).symm ▸ (P.sound c a ha).1⟩
      · obtain ⟨hLink,hMem⟩ := ih r l (r a) (P.next a) path hS
        constructor
        · cases path with
          | nil => exact (paired_path_nil_false _ _ _ _ _ _ _ _ hS).elim
          | cons b path =>
            have hb : b∈P.catalog (P.next a) := paired_path_head_mem _ _ _ _ _ _ _ _ _ _ hS
            obtain ⟨e,hf,he⟩ := (P.sound (P.next a) b hb).2.2
            rw [P.childFocus c a ha] at hf
            have he' : e∈faceEdges (P.kind a) := (Finset.mem_sdiff.mp hf).1
            exact List.isChain_cons_cons.mpr ⟨fun h0 => Finset.disjoint_left.mp h0 he' (mem_faceEdges.mpr he),hLink⟩
        · intro o ho
          rcases List.mem_cons.mp ho with he|ho
          · exact he.symm ▸ (P.sound c a ha).1
          · exact hMem o ho

end
end JSP960.TrueFourCycle
