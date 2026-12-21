module

public import SATReverseVisibleAgreement
@[expose] public section

/-! Lift ancestral agreement through one complete clause, recording the
rank of the entrance among the two *remaining* slots at each exit. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def backTag {m : ℕ} (s : Bool) (sign : Fin m → Bool) (i j : Fin m) : RouteDigit :=
  portCode (fun l => if s then false else decide (sign l=sign j)) j i

inductive WordAgrees (d : ℕ) (s : Bool) (v : List RouteDigit) :
    AtWordPort (SignedLiteralEdgeReport d) → AtWordPort (SignedLiteralEdgeReport d) → Prop where
  | atEntry {m : ℕ} {x y : Fin m → SignedLiteralEdgeReport d} (i : Fin m)
      (h : ∀ j, (x j).1=(y j).1)
      (ho : ∀ j,j≠i → Agrees d (!s) (backTag s (fun l=>(x l).1) i j::v) (x j) (y j)) :
      WordAgrees d s v ⟨⟨m,x⟩,i⟩ ⟨⟨m,y⟩,i⟩

theorem WordAgrees.same {d : ℕ} (s : Bool) (v : List RouteDigit) (x : AtWordPort (SignedLiteralEdgeReport d)) :
    WordAgrees d s v x x := .atEntry x.2 (fun _=>rfl) (fun _ _=>.same _ _ _)

def older (i j : Fin 3) : Bool := decide (0 < i.val ∧ (1 < i.val ∨ j.val=2))

theorem backTag_clause (i j : Fin 3) (h : j≠i) (sign : Fin 3→Bool) :
    backTag true sign i j=pairSide (older i j) := by
  have he : ∀ i j : Fin 3,j≠i → portCode (fun _=>false) j i=pairSide (older i j) := by decide
  exact he i j h

theorem clause_snapshots_same {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
    (h : Agrees d true v a b) (i j : Fin 3) (hji : j≠i)
    (r t : ClauseHalfSnapshot d) (s : Bool) :
    Agrees d false (pairSide (older i j)::v)
      (s,snapshotEdgeReport d (literalFront j (literalBack i (knownClauseParent d a.2,r,t))))
      (s,snapshotEdgeReport d (literalFront j (literalBack i (knownClauseParent d b.2,r,t)))) := by
  have hb : a.2.2.1=b.2.2.1 := congrArg Prod.fst h.2.1
  have hc (k : Fin (d+1)) : Censored k.val v (a.2.1 k).1 (b.2.1 k).1 := by
    have hk := h.2.2 k
    rw [ite_eq_left rfl] at hk
    exact hk.2
  fin_cases i <;> fin_cases j <;> try exact (hji rfl).elim
  all_goals
    refine ⟨rfl,?_,fun k=>?_⟩
    · simp [snapshotEdgeReport,literalFront,literalBack,knownClauseParent,hb]
    · rw [ite_eq_right (by decide)]
      first | exact ⟨rfl,.left (hc k) _⟩ | exact ⟨rfl,.right (hc k) _⟩

theorem clause_lift {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
    (h : Agrees d true v a b) (z : ClauseRecord × ClauseMarkWorld) :
    WordAgrees d true v
      (clauseContinuationRead d (knownClauseParent d a.2) z)
      (clauseContinuationRead d (knownClauseParent d b.2) z) := by
  refine WordAgrees.atEntry z.2.1 (fun _=>rfl) ?_
  intro j hj
  rw [backTag_clause _ _ hj]
  exact clause_snapshots_same h z.2.1 j hj
    (clauseHalfSnapshot d z.1.1.1 z.1.2.1)
    (clauseHalfSnapshot d z.1.1.2 z.1.2.2) (z.2.2 j)

#print axioms clause_lift
end Response.SATModel.ReverseReport
