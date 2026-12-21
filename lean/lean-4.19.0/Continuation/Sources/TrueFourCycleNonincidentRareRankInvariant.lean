module

public import TrueFourCycleFixedCutoffRankTrace
public import TrueFourCycleFourTerminalOverflowAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem raw_replica_walk_same_chamber {os : List Offer} {m D : ℕ}
    (e : Fin m≃(OfferType os×Fin 2)) (x y : OfferType os×Fin 2→ℝ)
    (hx : x∈PriorityClockLaw.chamber e) (hy : y∈PriorityClockLaw.chamber e)
    (pick : Offer→Fin 2) :
    rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D ↔
      rawOfferWalkWithin os.toFinset (rawReplicaPriority os y pick) D := by
  have hX : StrictMono (x∘e) := hx
  have hY : StrictMono (y∘e) := hy
  apply raw_offer_walk_congr_rank
  intro a ha b hb
  let A : OfferType os := ⟨a,ha⟩
  let B : OfferType os := ⟨b,hb⟩
  let u := (A,pick a)
  let v := (B,pick b)
  have h : x u<x v ↔ y u<y v := by
    rw [show x u<x v ↔ e.symm u<e.symm v from by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
        hX.lt_iff_lt (a:=e.symm u) (b:=e.symm v)]
    exact (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (hY.lt_iff_lt (a:=e.symm u) (b:=e.symm v)).symm)
  simpa [u,v,A,B,rawReplicaPriority,ha,hb] using h

theorem mixed_trace_eq_flatmap {O C V : Type*} [LinearOrder V]
    {g : Graph} {os : List Offer} (P : Presentation O C g os) (k : ℕ)
    (Js : List (MixedJob O C V)) :
    mixedTrace P k Js=Js.flatMap (mixedJobTrace P k) := by
  induction Js with
  | nil => rfl
  | cons j js ih => simp only [mixedTrace,List.flatMap_cons,ih]

theorem real_four_overflow_same_chamber
    {Root : Type*} {g : Graph} {os : List Offer}
    {B D n m : ℕ} {e f : Edge} {seen : Finset ℕ} {d eta : ℝ}
    (C : ActualFourOverflowHost Root g os B D n e f seen d eta) (hC : C.t=2)
    (q : Fin m≃(OfferType os×Fin 2)) (x y : OfferType os×Fin 2→ℝ)
    (hx : x∈PriorityClockLaw.chamber q) (hy : y∈PriorityClockLaw.chamber q)
    (hX : ∀ i,x i≤1) (hY : ∀ i,y i≤1) :
    actualFourOverflow C x ↔ actualFourOverflow C y := by
  let P := actualPresentation Root g os B C.init
  have hTrace : mixedTrace P D (actualFourTerminalJobs C.pivot x C.a C.b C.t) =
      mixedTrace P D (actualFourTerminalJobs C.pivot y C.a C.b C.t) := by
    rw [mixed_trace_eq_flatmap,mixed_trace_eq_flatmap,List.flatMap_def,List.flatMap_def]
    congr 1
    unfold actualFourTerminalJobs
    rw [List.map_ofFn,List.map_ofFn]
    congr 1
    funext j
    let key (o : Address Root g os B) := (o.2,fourTerminalReplica C.pivot j o.2.val)
    let r := if j.val<2 then C.a else C.b
    have hEq := (fixed_cutoff_two_timed_rank_trace q x hx hX key P.catalog P.next D r).trans
      (fixed_cutoff_two_timed_rank_trace q y hy hY key P.catalog P.next D r).symm
    have ht (z : OfferType os×Fin 2→ℝ) :
        (fun o : Address Root g os B=>rawReplicaPriority os z
          (fourTerminalReplica C.pivot j) o.2.val)=z∘key := by
      funext a
      exact rawReplicaPriority_on_type _ _ _ a.2
    simpa only [Function.comp_apply,mixedJobTrace,ht,hC,r] using congrArg Prod.fst hEq
  have hxI : Function.Injective x := by
    have hh : StrictMono (x∘q) := hx
    intro a b hab
    apply q.symm.injective
    exact hh.injective (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hab)
  have hyI : Function.Injective y := by
    have hh : StrictMono (y∘q) := hy
    intro a b hab
    apply q.symm.injective
    exact hh.injective (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hab)
  unfold actualFourOverflow
  rw [show mixedTrace (actualPresentation Root g os B C.init) D
       (actualFourTerminalJobs C.pivot x C.a C.b C.t)=_ from hTrace]
  simp only [hxI,hyI,true_and]
  exact and_congr (forall_congr' (fun pick=>(raw_replica_walk_same_chamber q x y hx hy pick).not)) Iff.rfl

end
end JSP960.TrueFourCycle
