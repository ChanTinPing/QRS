module

public import TrueFourCycleNativeTaggedRowBridge
@[expose] public section

/-! A genuine positive side row and its actual pinned clock imply
the fresh half of the fixed-code certificate after zeroing all
old coordinates. The likelihood is unchanged, because the
whole branch cone is in the unread set. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open Set MeasureTheory
noncomputable section
variable {R I P Rep Q : Type*}
variable {g : Graph} {os : List Offer} {B : ℕ}

theorem fresh_retained_event_is_unchanged_by_filling_unread
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address R g os B) (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ))
    (key : (Address R g os B×Rep)↪Q) (free : Q→Prop) [DecidablePred free]
    (hFreePin : ∀ p,free (key (pin p,rPin p)))
    (hFreeSide : ∀ i q,q∈Cone (a i)→free (key (q,rSide i q)))
    (x : Q→ℝ) :
    (fun q=>fillUnread free (fun i : {q // free q}=>x i.val) (key q))
      ∈retainedGateEvent a fuel pin rPin rSide slot F ↔
    (x∘key)∈retainedGateEvent a fuel pin rPin rSide slot F := by
  let fill := fun q=>fillUnread free (fun i : {q // free q}=>x i.val) (key q)
  have hW (p : Address R g os B×Rep) (hp : free (key p)) : fill p=x (key p) := by
    simp [fill,fillUnread,hp]
  have hTime (p : P) : fill (pin p,rPin p)=x (key (pin p,rPin p)) := hW _ (hFreePin p)
  have hA (i : I) : fill (a i,rSide i (a i))=x (key (a i,rSide i (a i))) :=
    hW _ (hFreeSide i _ (self_cone _))
  have hB (i : I) :
      rawFailed (a i) (fuel i) (fun q=>fill (q,rSide i q)) ↔
      rawFailed (a i) (fuel i) (fun q=>x (key (q,rSide i q))) := by
    unfold rawFailed
    rw [branch_congr (a i) (fuel i) (hCap i) _ _ (fun q hq=>hW _ (hFreeSide i q hq))]
  change fill∈retainedGateEvent a fuel pin rPin rSide slot F ↔ _
  simp only [retainedGateEvent,mem_ofPred_eq,Function.comp_apply,hTime,hA,hB]

theorem retained_tagged_gates_from_actual_positive_rows
    (row : I→List (Address R g os B))
    (fuel : I→ℕ) (pin : P↪Address R g os B)
    (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ))
    (x : Address R g os B×Rep→ℝ)
    (hOrder : (fun p=>x (pin p,rPin p))∈F)
    (hPaid : ∀ i,privateRowPass (row i) (fuel i) (x (pin (slot i),rPin (slot i)))
      (fun a=>x (a,rSide i a))) :
    x∈retainedGateEvent (fun a : Σ i : I,{a // a∈row i}=>a.2.val) (fun i=>fuel i.1) pin
      rPin (fun i=>rSide i.1) (fun i=>slot i.1) F := by
  refine ⟨hOrder,?_⟩
  intro a ha
  exact (private_row_pass_iff _ _ _ _).mp (hPaid a.1) a.2.val a.2.property ha

end
end JSP960.TrueFourCycle

