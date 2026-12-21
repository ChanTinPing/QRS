module

public import CriticalQueryCanonicalReplay
public import CriticalQueryTrueChronology
@[expose] public section

/-!
# Fixed-length chronology extracted from a supported canonical transcript
This turns the exact one-sample replay into a time-indexed true FIFO chart,
as required by both adaptive accounting theorems.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def observedAt (ys : List (Observation V)) (t : ℕ) : Observation V :=
  (ys[t]?).getD (.batch ∅ ∅)

theorem TrueBFSRun.indexed (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    ∃ d : ℕ→LiveState V,d 0=T ∧ d ys.length=F ∧
      ∀ t < ys.length,TrueBFSStep G S (d t) (observedAt ys t) (d (t+1)) := by
  induction h with
  | nil T => exact ⟨fun _=>T,rfl,rfl,by simp⟩
  | cons T U F y ys hStep hTail ih =>
    obtain ⟨d,h0,hL,hstep⟩ := ih
    let e : ℕ→LiveState V := fun t=>match t with | 0 => T | t+1 => d t
    refine ⟨e,rfl,hL,?_⟩
    intro t ht
    cases t with
    | zero => simpa only [e,observedAt,List.getElem?_cons_zero,Option.getD_some,h0] using hStep
    | succ t =>
      have ht' : t<ys.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ht
      simpa only [e,observedAt,List.getElem?_cons_succ] using hstep t ht'

theorem canonical_true_chronology (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (ys : List (Observation V))
    (hTrace : canonicalTrace G (initCanonical P r hr) ys) (hFeasible : feasible P r ys) :
    ∃ S∈P.powersetCard r,∃ C : TrueChronology G P S ys.length,
       C.state ys.length=(finalCanonical G (initCanonical P r hr) ys).state ∧
       ∀ t,C.obs t=observedAt ys t := by
  obtain ⟨S,hS,h⟩ := initial_canonical_genuine_replay G P r hr ys hTrace hFeasible
  obtain ⟨d,h0,hE,hs⟩ := h.indexed G S
  exact ⟨S,hS,⟨d,observedAt ys,h0,hs⟩,hE,fun _=>rfl⟩

#print axioms canonical_true_chronology
end
end JSP960.CriticalQuery.FixedSample
