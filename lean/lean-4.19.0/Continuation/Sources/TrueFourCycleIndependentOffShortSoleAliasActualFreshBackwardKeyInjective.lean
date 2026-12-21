module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshGoodReverseFibre
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_short_actual_back_raw_length
    {G : Graph} {T : Finset Offer} (R : List (OffFreshBackwardMove G T)) :
    ∀ f : CutEdge G,(offShortOldForwardFromBack f R).length=R.length := by
  induction R with
  | nil => simp [offShortOldForwardFromBack]
  | cons r R ih => intro f; simp [offShortOldForwardFromBack,ih]

/-- Equal forward raw prefixes do not identify different counted
actual backward sequences. Original root and pivot may be used
to reconstruct each true physical exit, not merely its type. -/
theorem off_short_actual_back_raw_recovery
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (s s' : OffFreshBackwardState G) (k : ℕ)
    (R R' : List (OffFreshBackwardMove G T))
    (hR : R∈offShortTrueBackToRoot hw e k s)
    (hR' : R'∈offShortTrueBackToRoot hw e k s')
    (hEq : offShortOldForwardFromBack s.1 R=offShortOldForwardFromBack s'.1 R') :
    s.1=s'.1 ∧ R=R' := by
  obtain ⟨D,hD,_⟩ := off_short_true_back_to_root_decorates_uniquely hw e s k R hR
  obtain ⟨D',hD',_⟩ := off_short_true_back_to_root_decorates_uniquely hw e s' k R' hR'
  let A := D.val.reverse.map OffNativeTrunkStep.flip
  let B := D'.val.reverse.map OffNativeTrunkStep.flip
  have ha : offNativeTrunkChain hw e A s.1 :=
    off_native_trunk_chain_reverse hw D.val s.1 e D.property.2
  have hb : offNativeTrunkChain hw e B s'.1 :=
    off_native_trunk_chain_reverse hw D'.val s'.1 e D'.property.2
  have h₁ : offShortOldForwardFromBack s.1 R=A.map OffNativeTrunkStep.raw := by
    rw [←hD]
    exact off_short_old_back_recovers_forward hw D.val s.1 e D.property.2
  have h₂ : offShortOldForwardFromBack s'.1 R'=B.map OffNativeTrunkStep.raw := by
    rw [←hD']
    exact off_short_old_back_recovers_forward hw D'.val s'.1 e D'.property.2
  have hAB := off_native_decorated_raw_injective hw A B e s.1 s'.1 ha hb
    (h₁.symm.trans (hEq.trans h₂))
  have hs : s.1=s'.1 := Subtype.ext
    ((off_native_decorated_raw_end hw A e s.1 ha).symm.trans
      (by rw [hAB]; exact off_native_decorated_raw_end hw B e s'.1 hb))
  have hDD := congrArg (fun L : List (OffNativeTrunkStep G T)=>L.reverse.map OffNativeTrunkStep.flip) hAB
  have hRaw : D.val=D'.val := by
    simpa [A,B,List.map_reverse,List.map_map,Function.comp_def,OffNativeTrunkStep.flip] using hDD
  exact ⟨hs,hD.symm.trans ((congrArg (List.map OffNativeTrunkStep.move) hRaw).trans hD')⟩

end
end JSP960.TrueFourCycle
