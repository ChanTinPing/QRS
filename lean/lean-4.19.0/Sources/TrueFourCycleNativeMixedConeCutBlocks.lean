module

public import TrueFourCycleNativeActualConePortfolio
public import TrueFourCycleNativeStagePriority
@[expose] public section

/-! Canonical length slicing of a literal mixed timed tape. A
stopped action belongs to one local prefix, and every such prefix
keeps the genuine scanner from its own root and selector. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def cutMixedJobBlocks (P : Presentation O C g os) (D : ℕ) :
    (Js : List (MixedJob O C V)) → ℕ → Fin Js.length → List (Action C O)
  | [],_,j => j.elim0
  | J::Js,k,j => Fin.cases ((mixedJobTrace P D J).take k)
    (cutMixedJobBlocks P D Js (k-(mixedJobTrace P D J).length)) j

theorem cutMixedJobBlocks_local_prefix
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V)) (k : ℕ)
    (j : Fin Js.length) :
    cutMixedJobBlocks P D Js k j <+: mixedJobTrace P D Js[j.val] := by
  induction Js generalizing k with
  | nil => exact j.elim0
  | cons J Js ih =>
    refine Fin.cases ?_ (fun q=>?_) j
    · exact List.take_prefix _ _
    · simpa only [cutMixedJobBlocks,Fin.cases_succ,Fin.val_succ,List.getElem_cons_succ] using ih _ q

theorem cutMixedJobBlocks_mem
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V)) (k : ℕ)
    (a : Action C O) :
    a∈(mixedTrace P D Js).take k ↔ ∃ j : Fin Js.length,a∈cutMixedJobBlocks P D Js k j := by
  induction Js generalizing k with
  | nil => simp [mixedTrace]
  | cons J Js ih =>
    simp only [mixedTrace,List.take_append_eq_append_take,List.mem_append,ih]
    constructor
    · rintro (ha|⟨j,hj⟩)
      · exact ⟨(0 : Fin (Js.length+1)),ha⟩
      · exact ⟨j.succ,hj⟩
    · rintro ⟨j,hj⟩
      cases j using Fin.cases with
      | zero => exact Or.inl hj
      | succ i => exact Or.inr ⟨i,hj⟩

theorem actual_mixed_prefix_cut_blocks
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V))
    {xs : List (Action C O)} (hPref : xs<+:mixedTrace P D Js) (seen : Finset ℕ)
    (hSeen : ∀ j : Fin Js.length,coversFocus seen (P.data Js[j.val].root).focus) :
    let parts := cutMixedJobBlocks P D Js xs.length
    (∀ a,a∈xs ↔ ∃ j,a∈parts j) ∧
    (∀ j,parts j<+:mixedJobTrace P D Js[j.val]) ∧
    (∀ j,Chronology P seen (parts j)) ∧
    (∀ j,Causal P.next ({Js[j.val].root},∅) (parts j)) := by
  intro parts
  have hTake : (mixedTrace P D Js).take xs.length=xs := by
    obtain ⟨endPart,hE⟩ := hPref
    rw [←hE,List.take_left]
  have hP := cutMixedJobBlocks_local_prefix P D Js xs.length
  refine ⟨fun a=>hTake ▸ cutMixedJobBlocks_mem P D Js xs.length a,hP,?_,?_⟩
  · intro j
    let J := Js[j.val]
    obtain ⟨tail,hT⟩ := hP j
    have hh : Chronology P seen (mixedJobTrace P D J) :=
      timed_safe P J.get D J.root J.cutoff seen (hSeen j)
    exact (hT ▸ hh).prefix P
  · intro j
    let J := Js[j.val]
    obtain ⟨tail,hT⟩ := hP j
    have hh : Causal P.next ({J.root},∅) (mixedJobTrace P D J) :=
      timed_causal J.get P.catalog P.next D J.root J.cutoff ({J.root},∅) rfl
    exact (hT ▸ hh).prefix

end
end JSP960.TrueFourCycle

