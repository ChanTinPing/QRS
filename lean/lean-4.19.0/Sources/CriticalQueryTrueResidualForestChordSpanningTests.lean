module

public import CriticalQueryTrueResidualForestChordPieceBFS
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A connected piece pattern with h vertices supplies exactly h−1
clean tests at distinct physical target slots. Each later target lies
in a strictly later BFS piece, irrespective of the physical ancestry
within that piece. -/
theorem forest_piece_spanning_test_schedule (P U : Finset V) (key : V→V)
    (G : SimpleGraph ↥P) (r : ↥P)
    (hConn : ∀ v,G.Reachable v r) (F : Finset (V×V))
    (hEdge : ∀ a b,G.Adj a b → ∃ i∈U,∃ j∈U,
      key i=a.val ∧ key j=b.val ∧ ((i,j)∈F ∨ (j,i)∈F)) :
    ∃ a : V→Option V, ∃ level : V→ℕ,
      (U.filter (fun j=>(a j).isSome)).card=P.card-1 ∧
      ∀ j i,a j=some i → i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        level (key i)<level (key j) := by
  classical
  obtain ⟨depth,parent,_,hBFS⟩:=forest_piece_bfs_parent G r hConn
  let K := {v : P // v≠r}
  have hPick (v : K) : ∃ i∈U,∃ j∈U,
      key i=(parent v.1).val ∧ key j=v.1.val ∧ ((i,j)∈F ∨ (j,i)∈F) :=
    hEdge (parent v.1) v.1 (hBFS v.1 v.2).1
  choose origin hOrigin target hTarget hKey₁ hKey₂ hTests using hPick
  have hInj : Function.Injective target := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    rw [←hKey₂ x,←hKey₂ y,he]
  let level := fun v=>if hv : v∈P then depth ⟨v,hv⟩ else 0
  let a := fun j=>if h : ∃ v : K,target v=j then some (origin (Classical.choose h)) else none
  have hSet : (U.filter (fun j=>(a j).isSome))=(univ : Finset K).image target := by
    ext j
    simp only [mem_filter,mem_image,mem_univ,true_and]
    by_cases h : ∃ v : K,target v=j
    · obtain ⟨v,hv⟩ := h
      have h' : ∃ v : K,target v=j := ⟨v,hv⟩
      simp [a,←hv,hTarget v]
    · simp [a,h]
  refine ⟨a,level,?_,?_⟩
  · rw [hSet,card_image_of_injective _ hInj,card_univ,Fintype.card_subtype_compl]
    simp
  · intro j i h
    unfold a at h
    split at h
    · rename_i hex
      let v := Classical.choose hex
      have hv : target v=j := Classical.choose_spec hex
      have hi : origin v=i := Option.some.inj h
      rw [←hv,←hi]
      refine ⟨hOrigin v,hTarget v,hTests v,?_⟩
      unfold level
      rw [hKey₁ v,hKey₂ v,dite_eq_left (parent v.1).2,dite_eq_left v.1.2]
      exact (hBFS v.1 v.2).2
    · contradiction
end
end JSP960.CriticalQuery.FixedSample
