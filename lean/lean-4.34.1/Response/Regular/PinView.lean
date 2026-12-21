module

public import Response.Regular.PinRule
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

def stamp (I : Finset A) (a : A) := if a ∈ I then ({a} : Finset A) else ∅

structure PinView (R : PinRule ι A Γ) where
  selected : Γ → Finset A
  atSlot : Γ → ι → Finset A
  subset : ∀ g i, atSlot g i ⊆ selected g
  unique : ∀ g i j c, c ∈ atSlot g i → c ∈ atSlot g j → i = j
  recover : ∀ g h, selected g = selected h → atSlot g = atSlot h → g = h
  permit : ∀ g i a, R.permit g i a = if stamp (selected g) a = atSlot g i then 1 else 0
  flag : ∀ g i a, R.flag g i a = decide (a ∈ atSlot g i)

def softView (S : Finset A) : PinView (softRule (ι:=ι) S) where
  selected := id
  atSlot _ _ := ∅
  subset _ _ := Finset.empty_subset _
  unique _ _ _ _ h := (Finset.notMem_empty _ h).elim
  recover _ _ h _ := h
  permit g i a := by by_cases h : a ∈ g <;> simp [softRule,stamp,h]
  flag g i a := by simp [softRule]

def selectCode (w : A → PinCode ι) := Finset.univ.filter fun c => w c ≠ none
def pinsAt (w : A → PinCode ι) (i : ι) := Finset.univ.filter fun c => w c = some (some i)

omit [Fintype ι] [DecidableEq A] in
theorem recover_code (w v : A → PinCode ι) (a : selectCode w = selectCode v)
    (b : pinsAt w = pinsAt v) : w = v := by
  funext c
  have e : w c ≠ none ↔ v c ≠ none := by
    simpa [selectCode] using (show c ∈ selectCode w ↔ c ∈ selectCode v by rw [a])
  have j (i) : w c = some (some i) ↔ v c = some (some i) := by
    simpa [pinsAt] using (show c ∈ pinsAt w i ↔ c ∈ pinsAt v i by rw [b])
  cases l : w c with
  | none => exact (not_ne_iff.mp (mt e.mpr (not_ne_iff.mpr l))).symm
  | some r =>
    cases r with
    | some i => exact ((j i).mp l).symm
    | none =>
      cases u : v c with
      | none => exact (e.mp (by simp [l]) u).elim
      | some m =>
        cases m with
        | none => rfl
        | some i => have h := (j i).mpr u; simp [l] at h

end Response.Regular
