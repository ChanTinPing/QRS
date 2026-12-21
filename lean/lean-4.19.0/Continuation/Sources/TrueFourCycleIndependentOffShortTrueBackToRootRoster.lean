module

public import TrueFourCycleIndependentOffShortActualNonnestedPrefix
public import TrueFourCycleIndependentOffShortTruePivotClock
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offShortTrueBackToRoot
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) :
    ℕ → OffFreshBackwardState G → Finset (List (OffFreshBackwardMove G T))
  | 0,s=>if s.1=e then {[]} else ∅
  | k+1,s=>(offFreshShortBackwardOrdinary G T hw s).biUnion (fun m=>
      (offShortTrueBackToRoot hw e k (offFreshShortBackwardEnroll s m)).image (List.cons m))

theorem off_short_true_back_to_root_card_succ
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (k : ℕ) (s : OffFreshBackwardState G) :
    (offShortTrueBackToRoot hw e (k+1) s).card =
      ∑ m∈offFreshShortBackwardOrdinary G T hw s,
        (offShortTrueBackToRoot hw e k (offFreshShortBackwardEnroll s m)).card := by
  rw [offShortTrueBackToRoot,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    exact Finset.card_image_of_injective _ (fun _ _ h=>List.cons_injective h)
  · intro x _ y _ hNe
    apply Finset.disjoint_left.mpr
    intro W hx hy
    obtain ⟨L,_,hL⟩ := Finset.mem_image.mp hx
    obtain ⟨R,_,hR⟩ := Finset.mem_image.mp hy
    exact hNe (List.cons.inj (hL.trans hR.symm)).1

theorem off_short_true_back_to_root_legal
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) :
    ∀ k (s : OffFreshBackwardState G) (W : List (OffFreshBackwardMove G T)),
      W∈offShortTrueBackToRoot hw e k s→
      W.length=k ∧ offFreshActualBackwardLegal hw s W ∧
      (W.foldl offFreshShortBackwardEnroll s).1=e := by
  intro k
  induction k with
  | zero =>
    intro s W hW
    by_cases he : s.1=e
    · have h : W=[] := by simpa [offShortTrueBackToRoot,he] using hW
      subst W
      exact ⟨rfl,trivial,he⟩
    · simp [offShortTrueBackToRoot,he] at hW
  | succ k ih =>
    intro s W hW
    obtain ⟨m,hm,hRest⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hRest
    obtain ⟨hlen,hLegal,hEnd⟩ := ih _ _ hV
    obtain ⟨hInc,hExit⟩ := Finset.mem_sigma.mp hm
    have hFocus := (Finset.mem_filter.mp hInc).2
    have hExit' := Finset.mem_erase.mp hExit
    exact ⟨by simp [hlen],⟨hFocus,hExit'.2,hExit'.1,hLegal⟩,hEnd⟩

end
end JSP960.TrueFourCycle