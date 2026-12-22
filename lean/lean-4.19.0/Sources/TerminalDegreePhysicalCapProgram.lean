module

public import TerminalDegreePhysicalTrialTokens
public import TerminalDegreeEarlyEntryDepth
@[expose] public section

/-! The actual verifier rejects only a repeated physical key or an
entry beyond a deterministic visit budget. The structural abort terms
are used in the analysis, not as extra tests in the implementation. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival Catalog Visits
noncomputable section
variable {O E K V : Type*} [DecidableEq K]

def degreeEntryBit : Event O→Bool
  | .enter _=>true
  | .read _=>false

def degreePhysicalCapReject (C : ℕ) (old : List (Event O×V)) : Event O→Bool
  | .enter _=>decide (C≤old.countP (degreeEntryBit ∘ Prod.fst))
  | .read _=>false

theorem degree_cap_allows_prefix
    (C : ℕ) (get : Event O→V) (pre : List (Event O)) (e : Event O)
    (post : List (Event O)) (hC : (pre++e::post).countP degreeEntryBit≤C) :
    degreePhysicalCapReject C ((pre.map (fun o=>(o,get o))).reverse) e=false := by
  cases e with
  | read o => rfl
  | enter o =>
    have hCnt : (pre++Event.enter o::post).countP degreeEntryBit=
        pre.countP degreeEntryBit+1+post.countP degreeEntryBit := by
      simp [List.countP_append,List.countP_cons,degreeEntryBit]
      omega
    have hPre : ((pre.map (fun o=>(o,get o))).reverse).countP (degreeEntryBit ∘ Prod.fst)=
        pre.countP degreeEntryBit := by
      simp [List.countP_reverse,List.countP_map,Function.comp_def]
    unfold degreePhysicalCapReject
    rw [hPre]
    exact decide_eq_false_iff_not.mpr (by omega)

theorem degree_censored_cap_allows_clean_trace
    (physical : Event O→K) (key : Event O→E) (x : E→V)
    (S : Finset K) (C : ℕ) (p : Program (Event O) V Bool)
    (hN : (((p.run (x∘key)).1).map physical).Nodup)
    (hOld : ∀ w∈(p.run (x∘key)).1,physical w∉S)
    (hCap : (p.run (x∘key)).1.countP degreeEntryBit≤C) :
    degreeCensoredEval physical key (degreePhysicalCapReject C) x S [] p=
      some (p.run (x∘key)).2 := by
  classical
  have hGood := degree_allowed_trace_of_audit physical key (degreePhysicalCapReject C) x S []
    (p.run (x∘key)).1 hN hOld (by
      intro a o b hW
      have hb : (a++o::b).countP degreeEntryBit≤C := hW ▸ hCap
      simpa only [List.append_nil] using
        degree_cap_allows_prefix C (fun z => x (key z)) a o b hb)
  rw [degree_censored_eval_full_trace,ite_eq_left hGood]

theorem degree_censored_cap_abort_cover
    (physical : Event O→K) (key : Event O→E) (x : E→V)
    (S : Finset K) (C : ℕ) (p : Program (Event O) V Bool)
    (hAbort : degreeCensoredEval physical key (degreePhysicalCapReject C) x S [] p=none) :
    ¬(((p.run (x∘key)).1).map physical).Nodup ∨
      (∃ w∈(p.run (x∘key)).1,physical w∈S) ∨ C<(p.run (x∘key)).1.countP degreeEntryBit := by
  classical
  by_contra! h
  rw [degree_censored_cap_allows_clean_trace physical key x S C p h.1 h.2.1 h.2.2] at hAbort
  contradiction

#print axioms degree_censored_cap_abort_cover
end
end JSP960.TerminalDegreeAdaptive
