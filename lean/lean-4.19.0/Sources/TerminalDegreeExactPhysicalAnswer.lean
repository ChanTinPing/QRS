module

public import TerminalDegreeScannerTraceRank
public import TerminalDegreeInstrumentedScanner
public import TerminalDegreeCensoredTrace
public import BookSingleSurvivalRealRankBridge
@[expose] public section

/-! The completed actual single-edge degree trial returns the literal
terminal adjacency bit of the same shared-priority removal process.
The mesh is only a finite value alphabet; the statement is for any
linearly ordered clock alphabet, given its strict physical rank. -/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival
open Catalog Visits Eager RealRankBridge Replay
noncomputable section
variable {R V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L m : ℕ}

theorem degree_actual_ordered_raw_answer
    (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (e : Fin m≃OfferType os) (x : OfferType os→V) (hOrder : StrictMono (x∘e))
    (t : V) (hT : ∀ a,x a<t) (fuel : ℕ) (hf : m≤fuel)
    (r : R) (focus : R→Finset (HostEdge g)) :
    (canonicalVisits (rootCall (L:=L) r (focus r)) fuel t (fun o=>x o.2)).2=true ↔
      ∀ a∈physicalFocus (focus r),a∈(scan g (List.ofFn (fun i : Fin m=>(e i).1))).1 := by
  classical
  let y (o : OfferType os) : ℝ := ((e.symm o).1:ℝ)/(m+1)
  have hm : (0:ℝ)<m+1 := by positivity
  have hy1 (o : OfferType os) : y o<1 := by
    apply (div_lt_one hm).mpr
    have hb := (e.symm o).2
    exact_mod_cast (show (e.symm o).val<m+1 by omega)
  have hyOrd : StrictMono (y∘e) := by
    intro a b hab
    change y (e a)<y (e b)
    simp only [y,Equiv.symm_apply_apply,div_lt_div_iff_of_pos_right hm]
    exact_mod_cast hab
  have hCmp (a b : Address R g os L) : x a.2<x b.2 ↔ y a.2<y b.2 := by
    have hX := hOrder.lt_iff_lt (a:=e.symm a.2) (b:=e.symm b.2)
    have hY := hyOrd.lt_iff_lt (a:=e.symm a.2) (b:=e.symm b.2)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hX.trans hY.symm
  have hCut (a : Address R g os L) : x a.2<t↔y a.2<1 := iff_of_true (hT _) (hy1 _)
  rw [canonical_degree_visits_comparison (rootCall r (focus r)) _ _ hCmp fuel t (1:ℝ) hCut]
  have h := actual_clock_book_on_chamber (L:=L) hi hg e y hyOrd hy1 fuel hf [r] focus
  have hSingleton :
      ((book (fun o : Address R g os L=>catalog (nextCall o)) fuel (rootInput [r] focus (1:ℝ))).run
        (fun o=>y o.2)).2=
      (canonicalVisits (rootCall (L:=L) r (focus r)) fuel (1:ℝ) (fun o=>y o.2)).2 := by
    have hh := congrArg Prod.snd
      (canonicalVisits_replays (rootCall (L:=L) r (focus r)) fuel (1:ℝ) (fun o=>y o.2))
    rw [hh]
    simp [book,rootInput,callScan,run_bind,Program.run]
    split <;> simp_all [Program.run]
  rw [←hSingleton]
  simpa using h

#print axioms degree_actual_ordered_raw_answer
end
end JSP960.TerminalDegreeAdaptive
