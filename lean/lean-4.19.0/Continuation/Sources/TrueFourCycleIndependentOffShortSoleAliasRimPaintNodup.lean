module

public import TrueFourCycleIndependentOffShortSoleAliasPostBirthDisjoint
public import TrueFourCycleIndependentOffShortSoleAliasFootprintErase
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The genuine child tops of a branch are pairwise distinct and
all are strictly above its incoming resource. -/
theorem off_short_actual_atlas_arm_tops
    (C : DegreeGateCoverChart) (s f : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C s W f) :
    (W.map (fun w=>w.1.c)).Nodup ∧ ∀ z∈W,s.2<z.1.c := by
  induction h with
  | empty => simp
  | step ht hChild hTail ih =>
    rename_i t g f W
    have hTop := degree_gate_child_top t g hChild
    have hP := (degree_gate_tree_parent_decreases C g t ht hChild).2
    constructor
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih.1⟩
      intro hRep
      obtain ⟨z,hz,hZ⟩ := List.mem_map.mp hRep
      exact (ih.2 z hz).ne (hTop.trans hZ.symm)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact t.bc
      · exact hP.trans (ih.2 z hz)

/-- Once the designated duplicate at the common meet is removed,
the genuine selected painted rim cannot contain another repeat.
The formal check comes from actual birth tops and exact shared
index; the paint check uses the full (not per-arm) sole defect. -/
theorem off_short_sole_alias_rim_paint_nodup
    (U : Finset ℕ) (paint : ℕ→ℕ) (b c : ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hSame : paint b=paint c)
    (hDefect : U.card-(U.image paint).card=1)
    (R : List ℕ) (hN : R.Nodup) (hU : ∀ x∈R,x∈U) (hC : c∉R) :
    (R.map paint).Nodup := by
  have hInj := off_short_single_defect_erase_inj U paint b c hb hc hne hSame hDefect
  induction R with
  | nil => simp
  | cons x R ih =>
    obtain ⟨hx,hN⟩ := List.nodup_cons.mp hN
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hN (fun y hy=>hU y (List.mem_cons_of_mem _ hy))
      (fun h=>hC (List.mem_cons_of_mem _ h))⟩
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have hXu : x∈U.erase c := Finset.mem_erase.mpr
      ⟨fun h=>hC (h ▸ List.mem_cons_self),hU _ List.mem_cons_self⟩
    have hYu : y∈U.erase c := Finset.mem_erase.mpr
      ⟨fun h=>hC (h ▸ List.mem_cons_of_mem _ hy),hU _ (List.mem_cons_of_mem _ hy)⟩
    exact hx ((hInj hYu hXu he) ▸ hy)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
