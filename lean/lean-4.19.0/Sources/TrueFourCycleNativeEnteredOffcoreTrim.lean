module

public import TrueFourCyclePreplantedCleanNoReturn
public import BookJointSurvivalBanPrune
@[expose] public section

/-! An actually entered branch outside the complete preplanted core
can be trimmed and reset on the same physical tape. This theorem
uses only its swept child block; no assumption is made about
hypothetical children after the first killer. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1200000 in
theorem preplanted_clean_entered_offcore_trim
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root₁ g os B₁) (Address Root₁ g os B₁)))
    (roots : Set (Call Root₁ g os B₁))
    (hCh : Chronology (actualPresentation Root₁ g os B₁ hinit) seen full)
    (hCa : Causal (actualPresentation Root₁ g os B₁ hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root₁ g os B₁ hinit) seed seen full=∅)
    {c : Call Root₁ g os B₁} {o : Address Root₁ g os B₁}
    (hInv : Action.invoke c o∈full) (hOff : ¬faceEdges o.2.val⊆seed)
    (p : OfferType os→ℝ) (hp : Function.Injective p) (k : ℕ) (t : ℝ)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall k (nextCall o) t).1 ⊆ full)
    (ban : Finset Offer) (hBan : ∀ T∈ban,faceEdges T⊆seed)
    (d : Call Root₂ g (trimOffers os ban) B₂) (hM : TrimMatch ban (nextCall o) d) :
    let a := timed (fun o=>p o.2) catalog nextCall k (nextCall o) t
    let b := timed (fun o=>p (thinType ban o.2)) catalog nextCall k d t
    ((reads b.1).map (fun o=>thinType ban o.2)).Perm
      (((reads a.1).filter (fun o=>decide (o.2.val∉ban))).map Prod.snd) ∧ a.2=b.2 := by
  classical
  intro a b
  let P := actualPresentation Root₁ g os B₁ hinit
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hCore := preplanted_clean_caller_core_or_outside P hHost hCh hCa hCanon hAll hR
    os.toFinset (fun T hT=>List.mem_toFinset.mpr hT) hZero
  let outside (c : Call Root₁ g os B₁) := ∀ e∈(P.data c).focus,e∉seed
  have hRoot : outside (P.next o) := hCore.2.2.2.1 c o hInv hOff
  have hC : Causal P.next ({P.next o},∅) a.1 := timed_causal _ _ _ _ _ _ ({P.next o},∅) rfl
  have hpure := hC.good_callers (G:=outside) (⟨fun d hd=>hd.symm ▸ hRoot,by simp⟩ : ReadyGood outside ({P.next o},∅))
    (fun c o ho hO=>hCore.2.2.1 c o (hBlock ho) hO)
  have hSafe (c : Call Root₁ g os B₁) (o : Address Root₁ g os B₁) (ho : Action.invoke c o∈a.1) :
      o.2.val∉ban := by
    intro hB
    have hCat := (hCh.invoked_face_known P (hBlock ho)).1
    obtain ⟨e,he,hE⟩ := (P.sound c o hCat).2.2
    exact hpure.2 c o ho e he (hBan _ hB (mem_faceEdges.mpr hE))
  have hExact := retained_assay_trim_reset hinit ban p hp k t (nextCall o) d hM hSafe
  exact ⟨hExact.1,hExact.2.symm⟩

end
end JSP960.TrueFourCycle

