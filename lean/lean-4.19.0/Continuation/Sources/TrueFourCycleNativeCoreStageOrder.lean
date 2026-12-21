module

public import TrueFourCycleNativeTrimmedTraceZero
public import TrueFourCycleNativeDeclaredReverseExtra
public import TrueFourCycleTripleTelescope
@[expose] public section

/-! Swapping the two passive/secondary-root slots does not alter
the clean completion event or actual support membership. This says
nothing about the identity of the original extra edge: that edge is
read from one canonical old chronology for owner uniqueness. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem actual_advance_eq_of_same_actions (P : Presentation O C g os)
    (seen : Finset ℕ) {u v : List (Action C O)} (h₁ : u⊆v) (h₂ : v⊆u) :
    advance P seen u=advance P seen v :=
  Finset.Subset.antisymm (advance_mono_action_subset P h₁) (advance_mono_action_subset P h₂)

theorem actual_extra_count_eq_of_same_advance (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {u v : List (Action C O)}
    (hU : Chronology P seen u) (hV : Chronology P seen v)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hAdv : advance P seen u=advance P seen v) :
    (extraSnapshot P seed seen u).card=(extraSnapshot P seed seen v).card := by
  let A := hU.birthLog P hHost hCanon hSeed
  let B := hV.birthLog P hHost hCanon hSeed
  have hA := birth_induced_excess_exact A
  have hB := birth_induced_excess_exact B
  have hN := enrolled_birth_labels_exact A
  have hM := enrolled_birth_labels_exact B
  have hEn : A.enrolled=B.enrolled := (hU.birthLog_enrolled P hHost hCanon hSeed).trans
    (hAdv.trans (hV.birthLog_enrolled P hHost hCanon hSeed).symm)
  have hSame : within A.enrolled A.host=within B.enrolled B.host := by
    have hh : A.host=B.host := rfl
    rw [hEn,hh]
  have hs := congrArg Finset.card hEn
  rw [hN,hM] at hs
  have hInit : A.initial = B.initial := rfl
  rw [hInit] at hs
  rw [hSame,hB] at hA
  have hSameSeed : A.seed = B.seed := rfl
  rw [hSameSeed] at hA
  rw [hU.extraSnapshot_eq P hHost hCanon hSeed,hV.extraSnapshot_eq P hHost hCanon hSeed]
  change A.extra.card=B.extra.card
  omega

theorem actual_core_clean_iff_of_same_actions (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {u v : List (Action C O)}
    (hU : Chronology P seen u) (hV : Chronology P seen v)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (h₁ : u⊆v) (h₂ : v⊆u) :
    extraSnapshot P seed seen u=∅ ↔ extraSnapshot P seed seen v=∅ := by
  rw [←Finset.card_eq_zero,←Finset.card_eq_zero]
  rw [actual_extra_count_eq_of_same_advance P hHost hU hV hCanon hSeed
    (actual_advance_eq_of_same_actions P seen h₁ h₂)]

theorem signed_brace_secondary_swap {d : ℕ} (i : Fin d)
    (F G H : (Fin d→ℝ)→ℝ) (x : RawTwoTape d) :
    activePassiveBrace i F G H x=activePassiveBrace i F H G x := by
  unfold activePassiveBrace
  rw [←pivotDiff_product,←pivotDiff_product]
  have hh : (fun z=>G z*H z)=(fun z=>H z*G z) := funext (fun z=>mul_comm _ _)
  rw [hh]

end
end JSP960.TrueFourCycle
