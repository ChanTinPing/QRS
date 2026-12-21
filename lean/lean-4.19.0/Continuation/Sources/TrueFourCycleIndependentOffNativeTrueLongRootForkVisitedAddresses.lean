module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkVisitedFocus
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_root_spoke_injective (x : ℕ) : Function.Injective (edge x) := by
  intro y z h
  exact (edge_eq_iff.mp h).elim And.right (fun h=>h.2.trans h.1)

theorem off_native_root_last_mem {L : List ℕ} {y : ℕ} (h : L.getLast?=some y) : y∈L := by
  obtain ⟨_,he⟩ := List.mem_getLast?_eq_getLast (show y∈L.getLast? by simp [h])
  rw [he]
  exact List.getLast_mem _

/-- At the root spoke the visited address is empty. At the last
spoke the visited address is exactly the selected arm. A sibling
read with the same physical type cannot create a second address. -/
theorem off_native_clean_root_visited_addresses
    (x s : ℕ) (L : List ℕ) (W O : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W)
    (hND : (s::L).Nodup) (hx : x∉s::L)
    (hO : DegreeGateSpineVisits (edge x s) W O) :
    (degreeGateWordEnd (edge x s) O=edge x s → O=[]) ∧
    (∀ u,(s::L).getLast?=some u → degreeGateWordEnd (edge x s) O=edge x u → O=W) := by
  induction L generalizing s W O with
  | nil =>
    cases W with
    | nil =>
      change O=[] at hO
      exact ⟨fun _=>hO,fun _ _ _=>hO⟩
    | cons w W => simp [OffShortAliasRimTrace] at hW
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hW
    | cons w W =>
      rcases w with ⟨q,e⟩
      obtain ⟨hF,he,hsy,hTail⟩ := hW
      change e=edge x y at he
      subst e
      have hN := List.nodup_cons.mp hND
      have hXt : x∉y::L := fun h=>hx (List.mem_cons_of_mem _ h)
      have hxs : x≠s := fun h=>hx (h ▸ List.mem_cons_self)
      have hxy : x≠y := fun h=>hXt (h ▸ List.mem_cons_self)
      have hNotRim (v : ℕ) : edge x v∉offShortAliasRimPathEdges (s::y::L) :=
        fun h=>hx (off_native_clean_path_edge_vertices _ x v h).1
      rcases hO with rfl|⟨f,hf,rfl⟩|⟨P,rfl,hP⟩
      · refine ⟨fun _=>rfl,?_⟩
        intro u hu hE
        have hU : s=u := off_native_root_spoke_injective x hE
        have hu' : (y::L).getLast?=some u := by simpa using hu
        exact False.elim (hN.1 (hU.symm ▸ off_native_root_last_mem hu'))
      · rcases off_native_root_link_child_split q x s y hF hxs hxy hsy f hf with rfl|rfl
        · constructor
          · intro h
            exact False.elim (hsy (off_native_root_spoke_injective x h).symm)
          · intro u hu h
            have hU : y=u := off_native_root_spoke_injective x h
            subst u
            have hL : L=[] := by
              cases L with
              | nil => rfl
              | cons v L =>
                have hu' : (v::L).getLast?=some y := by simpa using hu
                exact False.elim ((List.nodup_cons.mp hN.2).1 (off_native_root_last_mem hu'))
            subst L
            cases W with
            | nil => rfl
            | cons w W => simp [OffShortAliasRimTrace] at hTail
        · have hNo (u : ℕ) (hEq : edge s y=edge x u) : False :=
            hNotRim u (hEq ▸ mem_insert_self _ _)
          exact ⟨fun h=>False.elim (hNo s h),fun u _ h=>False.elim (hNo u h)⟩
      · have hEnd : degreeGateWordEnd (edge x s) ((q,edge x y)::P)=degreeGateWordEnd (edge x y) P := by
          simpa using degree_gate_word_end_append (edge x s) [(q,edge x y)] P
        rw [hEnd]
        constructor
        · intro h
          rcases off_native_clean_root_visited_focus x y L W P hTail hN.2 hXt hP with hP'|hP'
          · obtain ⟨v,hv,hEq⟩ := hP'
            have hs : s=v := off_native_root_spoke_injective x (h.symm.trans hEq)
            exact False.elim (hN.1 (hs.symm ▸ hv))
          · exact False.elim (hNotRim s (h ▸ mem_insert_of_mem hP'))
        · intro u hu h
          have hu' : (y::L).getLast?=some u := by simpa using hu
          exact congrArg (List.cons (q,edge x y)) ((ih y W P hTail hN.2 hXt hP).2 u hu' h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
