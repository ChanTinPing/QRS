module

public import BookJointSurvivalBanPrune
public import TrueFourCycleBackwardChildDisagreement
@[expose] public section

/-! A genuine successful core caller may invoke and reject a declared
core offer. Removing that root candidate is legitimate if each
noncore child it actually tries stays outside the forbidden types.
Do not require the stronger, usually false, no banned invocation
condition on the whole root call. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem timed_scanner_bit
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (p : Address Root g os B→ℝ) (k : ℕ) (t : ℝ) (c : Call Root g os B) :
    (timed p catalog nextCall k c t).2 = ((scanner (catalog∘nextCall) k t (catalog c)).run p).2 :=
  (congrArg Prod.snd (timed_forget p catalog nextCall k c t)).trans
    (congrArg Prod.snd (scannerVisits_replays (catalog∘nextCall) p k t (catalog c)))

theorem prune_failed_at_core_root_preserves_success
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (c : Call Root₁ g os B₁) (d : Call Root₂ g (trimOffers os ban) B₂)
    (hMatch : TrimMatch ban c d) (k : ℕ) (t : ℝ)
    (hGood : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true)
    (hSafe : ∀ o∈trimCatalog ban c, p o.2<t →
      ∀ a b, Action.invoke a b∈(timed (fun q=>p q.2) catalog nextCall k (nextCall o) (p o.2)).1 →
        b.2.val∉ban) :
    (timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) d t).2=true := by
  rw [timed_scanner_bit,scanner_succ_survives_iff] at hGood ⊢
  intro a ha hTime
  have haType := List.mem_map_of_mem (f:=fun o=>thinType ban o.2) ha
  have hBack := (trimCatalog_type_perm ban c d hMatch).mem_iff.mpr haType
  obtain ⟨b,hb,hKey⟩ := List.mem_map.mp hBack
  have hTime₀ : p b.2<t := hKey.symm ▸ hTime
  have hGood₀ := hGood b (List.mem_of_mem_filter hb) hTime₀
  have hMatch₀ := reduced_next_matches ban hinit c d hMatch b a hb ha hKey
  have hEq := (retained_assay_trim_reset hinit ban p hp k (p b.2) (nextCall b) (nextCall a)
     hMatch₀ (hSafe b hb hTime₀)).2
  change ((scanner (catalog∘nextCall) k (p b.2) (catalog (nextCall b))).run (fun o=>p o.2)).2=false at hGood₀
  change ((scanner (catalog∘nextCall) k (p (thinType ban a.2)) (catalog (nextCall a))).run
    (fun o=>p (thinType ban o.2))).2=false
  rw [←timed_scanner_bit] at hGood₀ ⊢
  simpa only [hKey] using hEq.trans hGood₀

end
end JSP960.TrueFourCycle

