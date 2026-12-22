module

public import TerminalDegreeActualSuffixChart
@[expose] public section

/-!
# Actual labelled births have a finite parent-role encoding

A bounded suffix is represented by finitely many ordered formal parent
recipes and an injective list of labels. The labels on old boundary
positions are deterministic given that suffix's actual prefix.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable section

theorem degree_fresh_labels (U : Finset ℕ) (xs : List ℕ)
    (h : degreeFreshAlong U xs) :
    xs.Nodup ∧ (∀ x∈xs,x∉U) := by
  classical
  induction xs generalizing U with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hn,hU⟩:=ih (insert z U) h.2
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · exact fun hz=>hU z hz (mem_insert_self ..)
    · intro x hx hX
      rcases List.mem_cons.mp hx with rfl|hh
      · exact h.1 hX
      · exact hU x hh (mem_insert_of_mem hX)

theorem degree_label_roster_nodup (U : Finset ℕ) (xs : List ℕ)
    (h : degreeFreshAlong U xs) :
    (U.toList++xs).Nodup := by
  classical
  obtain ⟨hn,hU⟩:=degree_fresh_labels U xs h
  exact List.nodup_append'.mpr ⟨nodup_toList _,hn,
    by intro x hx hx'; exact hU x hx' (mem_toList.mp hx)⟩

/-- Parallel concrete lists of birth and parent triples supply both
positive edges, and decode the complete physical word. -/
theorem degree_parent_chart_triples (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) :
    ∃ triples : List (ℕ×ℕ×ℕ),triples.length=zs.length ∧
      triples.map Prod.fst=zs ∧
      os.map faceVerts=triples.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      ∀ v∈triples,
        v.2.1∈U∪zs.toFinset ∧ v.2.2∈U∪zs.toFinset ∧
        edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset := by
  classical
  induction zs generalizing U last es os with
  | nil =>
    cases es <;> cases os
    · exact ⟨[],rfl,rfl,rfl,by simp⟩
    all_goals contradiction
  | cons z zs ih =>
    cases es with
    | nil => cases os <;> contradiction
    | cons e es =>
      cases os with
      | nil => contradiction
      | cons T os =>
        obtain ⟨tr,hl,hz,ht,hA⟩:=ih (insert z U) (some z) es os h.2
        have hHead := h.1
        refine ⟨(z,e.1,e.2)::tr,by simp [hl],by simp [hz],?_,?_⟩
        · simp only [List.map_cons, List.cons.injEq,ht,and_true]
          rw [hHead.2.2.2.2.2.1]
          ext a
          simp only [mem_insert,mem_singleton]
          tauto
        · intro w hw
          rcases List.mem_cons.mp hw with rfl|hw
          · exact ⟨mem_union_left _ hHead.1,mem_union_left _ hHead.2.1,
              hHead.2.2.2.2.2.2.1,hHead.2.2.2.2.2.2.2⟩
          · have hh := hA w hw
            have hIncl : (insert z U)∪zs.toFinset⊆U∪(z::zs).toFinset := by
              intro x hx
              simp only [mem_union,mem_insert,List.toFinset_cons] at hx ⊢
              tauto
            exact ⟨hIncl hh.1,hIncl hh.2.1,hh.2.2⟩

#print axioms degree_label_roster_nodup
#print axioms degree_parent_chart_triples
end
end JSP960.TerminalDegreeAdaptive
