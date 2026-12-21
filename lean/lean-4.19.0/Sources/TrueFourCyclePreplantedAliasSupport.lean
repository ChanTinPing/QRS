module

public import TrueFourCyclePreplantedCleanKeys
@[expose] public section

/-! A duplicate private address in the preplanted effective path now
produces the actual first diagnostic support code. The full cone
including its still unread suffix is in the charged support. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1600000 in
theorem preplanted_open_cone_alias_gives_support_code
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (D : ℕ) (jobs : List (MixedJob O C ℝ))
    {L n : ℕ} (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i) (hL : 3≤L)
    (hLive : conePathCore v vs⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hRoots : ∀ J∈jobs,(P.data J.root).focus⊆conePathCore v vs)
    (original : Finset Edge) (hOrg : conePathSeed v vs⊆original)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hEnabled : ∀ T∈offers,enabled original T=true)
    {pref : List (Action C O)} {c d : C} {o p : O}
    (hPrefix : pref++[Action.read d p] <+: mixedTrace P D jobs)
    (ho : Action.read c o∈pref)
    {e f : Edge} (he : e∈(P.data c).focus) (hf : f∈(P.data d).focus)
    (heF : e∈faceEdges (P.kind o)) (hfF : f∈faceEdges (P.kind p))
    (hNe : e≠f) (hSame : P.kind o=P.kind p)
    (hPrivate : ¬∃ j : Fin L,faceVerts (P.kind p)={v,vs j.castSucc,vs j.succ}) :
    let seed := conePathCore v vs
    let seen := extraSupport seed
    (∃ f ∈ within seen g.toFinset, f∉seed ∧ (insert f seed).card=3+2*(L-1)+2) ∨
      ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 21)
        (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
        M.card≤21 ∧ decodeCappedShape seed seen code=some (G,M,X) ∧
        X.card=3+2*(L-1+(b+1))+2 ∧ X⊆g.toFinset := by
  classical
  intro seed seen
  let core := offers.filter (fun T => decide (∃ j : Fin L,faceVerts T={v,vs j.castSucc,vs j.succ}))
  have hCore (T : Offer) (hT : T∈os) (hF : faceEdges T⊆seed) : T∈core :=
    named_open_cone_covers_all_enabled_core_faces v vs hv hL original hOrg offers hEnabled T (hOffer T hT) hF
  have hPrivate' : P.kind p∉core :=
    fun h => hPrivate (of_decide_eq_true (Finset.mem_filter.mp h).2)
  have hSeed : seed⊆within seen g.toFinset := seed_within hLive
  have hC : Chronology P seen (mixedTrace P D jobs) := mixedTrace_chronology P D jobs seen
    (fun J hJ e he => (Finset.mem_filter.mp (hSeed (hRoots J hJ he))).2)
  let roots : Set C := {a | ∃ J∈jobs,J.root=a}
  have hCausal : Causal P.next (roots,∅) (mixedTrace P D jobs) :=
    mixedTrace_causal P D jobs (roots,∅) (by intro J hJ; exact ⟨J,hJ,rfl⟩)
  have hR (a : C) (ha : a∈roots) : (P.data a).focus⊆seed := by
    obtain ⟨J,hJ,rfl⟩ := ha
    exact hRoots J hJ
  obtain ⟨rest,heq⟩ := hPrefix
  have hCP : Chronology P seen (pref++[Action.read d p]) :=
    Chronology.prefix P (heq.symm ▸ hC)
  have hAP : Causal P.next (roots,∅) (pref++[Action.read d p]) :=
    Causal.prefix (heq.symm ▸ hCausal)
  apply preplanted_path_first_geometric_diagnostic P hHost D jobs v vs hv (by omega)
    hLive hCanon hBound hRoots offers
  by_cases hOld : 0<(extraSnapshot P seed seen []).card
  · have hM := extraSnapshot_monotone_append P hHost (xs:=[]) (ys:=mixedTrace P D jobs) hC hCanon hSeed
    have hh := Finset.card_le_card hM
    simpa only [List.nil_append] using hOld.trans_le hh
  · have hh : extraSnapshot P seed seen [] = ∅ := Finset.card_eq_zero.mp (by omega)
    have hAll : within seen g.toFinset=seed := by
      have heq : extraSnapshot P seed seen []=within seen g.toFinset\seed := by
        have hV : timelineVisits P ([] : List (Action C O))=[] := rfl
        simp [extraSnapshot,advance_nil,hV,firstIntroductions,listedBirthEdges]
      rw [heq] at hh
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hh) hSeed
    have hPos := preplanted_attempted_alias_already_has_extra P hHost hCP hAP hCanon hAll
      hR offers core hOffer hCore ho he hf heF hfF hNe hSame hPrivate'
    have hM := extraSnapshot_monotone_append P hHost (xs:=pref) (ys:=Action.read d p::rest)
      (by simpa only [List.append_assoc,List.singleton_append] using (heq.symm ▸ hC :
        Chronology P seen ((pref++[Action.read d p])++rest))) hCanon hSeed
    have hCard := Finset.card_le_card hM
    have hEq : pref++Action.read d p::rest=mixedTrace P D jobs := by
      simpa only [List.append_assoc,List.singleton_append] using heq
    rw [hEq] at hCard
    exact hPos.trans_le hCard

end
end JSP960.TrueFourCycle

