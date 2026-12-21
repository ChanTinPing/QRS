module

public import SATEnergyCleanQueueCoverage
@[expose] public section

/-!
# The literal physical replay supplies a clean coverage proof on its no-abort event

The event reads only the original queried sockets and visited owners.
It is not an independence or graph-tree assumption. The queue is
always drained by its deterministic fuel, but only the no-abort
event permits using the stored window as the genuine dependency ball.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)

theorem CleanReplay.append {mate : S → S}
    {a b c : SocketQueue S V} {l r : List (S×S)}
    (h₁ : CleanReplay owner ports mate a l b) (h₂ : CleanReplay owner ports mate b r c) :
    CleanReplay owner ports mate a (l++r) c := by
  induction h₁ with
  | nil => exact h₂
  | idle h e _ ih => exact .idle h e (ih h₂)
  | read h _ ih => exact .read h (ih h₂)

theorem cleanReplay_step (mate : S → S) (q : SocketQueue S V) (x : S)
    (hSrc : ∀ y d tail,q.todo=(y,d)::tail → x=y)
    (hFresh : q.todo≠[] → owner (mate x)∉q.owners) :
    CleanReplay owner ports mate q [(x,mate x)] (stepQueue owner ports q (x,mate x)) := by
  rcases q with ⟨todo,seen⟩
  cases todo with
  | nil => exact .idle rfl (x,mate x) (.nil _)
  | cons a tail =>
    obtain ⟨y,d⟩ := a
    have he := hSrc y d tail rfl
    subst y
    have hy : owner (mate x)∉seen := hFresh (List.cons_ne_nil _ _)
    change CleanReplay owner ports mate ⟨(x,d)::tail,seen⟩ [(x,mate x)]
      (if x≠x ∨ owner (mate x)∈seen then _ else _)
    simp only [ne_eq,not_true_eq_false,false_or,hy,ite_false]
    exact .read hy (.nil _)

variable {A : Type} {rev : A → A} {col : S → A}

def LiteralNoAbort (start : SocketQueue S V) (dummy : S) (P : Pairing rev col) (N : ℕ) : Prop :=
  let next := scheduledSource owner ports start dummy
  ∀ n<N,
    let tr := mateTrace P next n
    let q := physicalQueue owner ports start tr
    q.todo≠[] → owner (P.mate (next tr))∉q.owners

theorem actualCleanReplay (start : SocketQueue S V) (dummy : S) (P : Pairing rev col) (N : ℕ)
    (good : LiteralNoAbort owner ports start dummy P N) :
    let next := scheduledSource owner ports start dummy
    let tr := mateTrace P next N
    CleanReplay owner ports P.mate start tr (physicalQueue owner ports start tr) := by
  let next := scheduledSource owner ports start dummy
  change CleanReplay owner ports P.mate start (mateTrace P next N) (physicalQueue owner ports start (mateTrace P next N))
  induction N with
  | zero => exact .nil _
  | succ N ih =>
    have h₀ : LiteralNoAbort owner ports start dummy P N := by
      intro j hj
      exact good j (by omega)
    let l := mateTrace P next N
    let q := physicalQueue owner ports start l
    let e := (next l,P.mate (next l))
    have htr : mateTrace P next (N+1)=l++[e] := by rw [mateTrace]
    have hq : physicalQueue owner ports start (l++[e])=stepQueue owner ports q e := by
      simp only [physicalQueue,List.foldl_append,List.foldl_cons,List.foldl_nil,q]
    rw [htr,hq]
    apply (ih h₀).append owner ports
    have hFresh : q.todo≠[] → owner (P.mate (next l))∉q.owners :=
      good N (Nat.lt_succ_self N)
    have hSrc (x : S) (d : ℕ) (tail : List (S×ℕ)) (h : q.todo=(x,d)::tail) : next l=x := by
      change (match q.todo with | [] => dummy | (x,_)::_ => x)=x
      rw [h]
    exact cleanReplay_step owner ports P.mate q (next l) hSrc hFresh

theorem actual_drained_coverage (D : ℕ) (hD : ∀ v,(ports v).length≤D)
    (start : SocketQueue S V) (dummy : S) (P : Pairing rev col)
    (good : LiteralNoAbort owner ports start dummy P (queuePotential D start)) :
    ∀ e∈start.todo, portCovered owner ports P.mate
      (mateTrace P (scheduledSource owner ports start dummy) (queuePotential D start)) e.2 e.1 :=
  cleanReplay_covers_of_empty owner ports P.mate
    (actualCleanReplay owner ports start dummy P _ good)
    (actualQueue_drains owner ports D hD start dummy P)

#print axioms actual_drained_coverage
end Response.SATModel.EnergyBridge.SocketQueue