module

public import SATReversePairCensor
@[expose] public section

/-! A relation on signed edges parametrized by the reverse route.
The two signs and both warning bits are unchanged. The current forward
half agrees at every depth; the reverse half agrees off that route.
This is not equality of the full edge labels at intermediate depths. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def Agrees (d : ℕ) (s : Bool) (v : List RouteDigit) (a b : SignedLiteralEdgeReport d) : Prop :=
  a.1=b.1 ∧ a.2.2=b.2.2 ∧ ∀ k : Fin (d+1),
    if s then
      (a.2.1 k).2=(b.2.1 k).2 ∧ Censored k.val v (a.2.1 k).1 (b.2.1 k).1
    else
      (a.2.1 k).1=(b.2.1 k).1 ∧ PairCensored k.val v (a.2.1 k).2 (b.2.1 k).2

theorem Agrees.same {d : ℕ} (s : Bool) (v : List RouteDigit) (a : SignedLiteralEdgeReport d) :
    Agrees d s v a a := by
  refine ⟨rfl,rfl,fun k=>?_⟩
  split
  · exact ⟨rfl,.same _ _⟩
  · exact ⟨rfl,.same _ _⟩

theorem Agrees.exhausted {d : ℕ} {s : Bool} {v : List RouteDigit}
    {a b : SignedLiteralEdgeReport d} (h : Agrees d s v a b) (hl : 2*d+1≤v.length) : a=b := by
  refine Prod.ext h.1 (Prod.ext ?_ h.2.1)
  funext k
  have hk := h.2.2 k
  split at hk
  · exact Prod.ext (hk.2.exhausted (by omega)) hk.1
  · exact Prod.ext hk.1 (hk.2.exhausted (by omega))

theorem Agrees.clause {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
    (h : Agrees d true v a b) :
    edgeLastClause d a.2=edgeLastClause d b.2 ∧
    (cutByCode d a.2 v).v.law=(cutByCode d b.2 v).v.law := by
  have hk := h.2.2 (Fin.last d)
  rw [ite_eq_left rfl] at hk
  have hb : a.2.2.2=b.2.2.2 := congrArg Prod.snd h.2.1
  exact ⟨Prod.ext hk.1 hb,hk.2.blind⟩

theorem Agrees.variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
    (h : Agrees d false v a b) :
    edgeLastVariable d a.2=edgeLastVariable d b.2 ∧
    (cutByCode d a.2 v).l.law.prod (cutByCode d a.2 v).r.law=
      (cutByCode d b.2 v).l.law.prod (cutByCode d b.2 v).r.law := by
  have hk := h.2.2 (Fin.last d)
  rw [ite_eq_right (by decide)] at hk
  exact ⟨Prod.ext hk.1 (congrArg Prod.fst h.2.1),hk.2.blind⟩

#print axioms Agrees.exhausted
#print axioms Agrees.variable
#print axioms Agrees.clause
end Response.SATModel.ReverseReport
