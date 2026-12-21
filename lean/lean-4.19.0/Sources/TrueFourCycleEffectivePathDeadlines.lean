module

public import TrueFourCycleEffectiveDeadlineRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

abbrev EffectivePathLifeKey (L : ℕ) := Fin (L+1) ⊕ Fin L

def effectiveLeftDeadline {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ) :
    EffectivePathLifeKey L→Option ℝ
  | Sum.inl i => if h0 : i.val=0 then some t
      else if i.val≤k then some (marks ⟨i.val-1,by omega⟩) else none
  | Sum.inr j => if j.val<k then some (marks j) else none

def effectivePathLifeRev {L : ℕ} : EffectivePathLifeKey L→EffectivePathLifeKey L :=
  Sum.map Fin.rev Fin.rev

def effectiveRightDeadline {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ)
    (i : EffectivePathLifeKey L) : Option ℝ :=
  effectiveLeftDeadline (fun j=>marks j.rev) k t (effectivePathLifeRev i)

theorem effective_path_life_rev_rev {L : ℕ} (i : EffectivePathLifeKey L) :
    effectivePathLifeRev (effectivePathLifeRev i)=i := by
  cases i <;> simp [effectivePathLifeRev]

end
end JSP960.TrueFourCycle
