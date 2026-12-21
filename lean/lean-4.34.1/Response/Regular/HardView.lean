module

public import Response.Regular.PinView
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem mem_stamp (I : Finset A) (b c : A) :
    c ∈ stamp I b ↔ b = c ∧ c ∈ I := by
  by_cases u : b = c
  · subst c; by_cases h : b ∈ I <;> simp [stamp,h]
  · by_cases h : b ∈ I <;> simp [stamp,h,u,Ne.symm u]

omit [Fintype ι] in
theorem pin_slots_stamp (w : A → PinCode ι) (i : ι) (b : A) :
    pinSlots w i b = if stamp (selectCode w) b = pinsAt w i then 1 else 0 := by
  have e (c) : codeAt c i b (w c) =
      if (c ∈ stamp (selectCode w) b ↔ c ∈ pinsAt w i) then 1 else 0 := by
    simp only [mem_stamp,selectCode,pinsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    cases w c with
    | none => simp [codeAt]
    | some j => simp [codeAt]
  unfold pinSlots
  simp_rw [e]
  split
  next h => exact Finset.prod_eq_one fun c _ => ite_eq_left (by rw [h])
  next h =>
    have g : ∃ c, ¬ (c ∈ stamp (selectCode w) b ↔ c ∈ pinsAt w i) := by
      by_contra! f
      exact h (Finset.ext f)
    obtain ⟨c,r⟩ := g
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right r)

def hardView (R U : Finset A) : PinView (hardRule (ι:=ι) R U) where
  selected := selectCode
  atSlot := pinsAt
  subset w i := by
    intro c h
    simp only [pinsAt,Finset.mem_filter] at h
    simp [selectCode,h.2]
  unique w i j c h k := by
    have m := (Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp k).2
    exact Option.some.inj (Option.some.inj m)
  recover := recover_code
  permit := pin_slots_stamp
  flag w i a := by simp [hardRule,pinFlag,pinsAt]

end Response.Regular
