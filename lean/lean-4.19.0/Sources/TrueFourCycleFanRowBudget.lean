module

public import TrueFourCycleEffectiveFan
@[expose] public section

/-! The actual omission burden of a declared effective fan is at most
two per resource, independent of its length. On the tetrahedral core
this bound is immediate from four vertices and no loops. -/
namespace JSP960.TrueFourCycle
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem fanRim_symm {L : ℕ} {u v : Fin L} : fanRim u v ↔ fanRim v u := by
  unfold fanRim
  tauto

private theorem openFanAdj_symm {L : ℕ} {u v : FanVertex L} :
    openFanAdj u v ↔ openFanAdj v u := by
  cases u <;> cases v
  all_goals first | rfl | exact fanRim_symm

private theorem plantedFanSeed_swap {L : ℕ} {u v w : FanVertex L} :
    plantedFanSeed u v w ↔ plantedFanSeed v u w := by
  cases u <;> cases v <;> cases w
  all_goals first | rfl | exact or_comm

theorem openFanTriangle_swap {L : ℕ} {u v w : FanVertex L} :
    openFanTriangle u v w ↔ openFanTriangle v u w := by
  unfold openFanTriangle
  constructor <;> intro h
  · exact ⟨openFanAdj_symm.mp h.1,openFanAdj_symm.mp h.2.2.1,
      openFanAdj_symm.mp h.2.1,fun h' => h.2.2.2 (plantedFanSeed_swap.mpr h')⟩
  · exact ⟨openFanAdj_symm.mp h.1,openFanAdj_symm.mp h.2.2.1,
      openFanAdj_symm.mp h.2.1,fun h' => h.2.2.2 (plantedFanSeed_swap.mp h')⟩

theorem openFan_all_rows_card {L : ℕ} (hL : 4 ≤ L) (u v : FanVertex L) :
    (Finset.univ.filter fun w : FanVertex L => openFanTriangle u v w).card ≤ 2 := by
  classical
  cases u with
  | inl a =>
    cases a
    cases v with
    | inl b => simp [openFanTriangle,openFanAdj]
    | inr j => exact openFan_spoke_row_card j
  | inr i =>
    cases v with
    | inl j =>
      cases j
      simpa only [@openFanTriangle_swap L (.inr i) (.inl ())] using openFan_spoke_row_card i
    | inr j =>
      have hSub : (Finset.univ.filter fun w : FanVertex L => openFanTriangle (.inr i) (.inr j) w)
          ⊆ {(.inl () : FanVertex L)} := by
        intro w hw
        have ht := (Finset.mem_filter.mp hw).2
        cases w with
        | inl a => cases a; exact Finset.mem_singleton_self _
        | inr k => exact (fanRim_no_triangle hL _ _ _ ht.1 ht.2.1 ht.2.2.1).elim
      exact (Finset.card_le_card hSub).trans (by simp)

end
end JSP960.TrueFourCycle

