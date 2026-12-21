module

public import SATReverseVariableJoinedLift
public import SATReversePanelBits
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

variable {x x' : Fin (m+1) → ClausePanel d} {i : Fin (m+1)}

theorem ArmShift.other (h : ArmShift x x' i v)
    (y : Fin n → ClausePanel d) (j : Fin n) :
    OutAgrees ((false,i.val)::v) (armResult false x y j.val) (armResult false x' y j.val) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    intro s
    refine ⟨rfl,fake_bits x x' y h.hits false j.val j.isLt,?_⟩
    intro k
    rw [ite_eq_left rfl]
    refine ⟨rfl,?_⟩
    rcases k with ⟨_|k,hk⟩
    · exact .same _ _
    · let l : Fin (d+1) := ⟨k,by omega⟩
      change Censored (k+1) _
        (readBareShape (k+1) (gatherStar (rawRead fakeClause ⟨m+1,x⟩,
          removeClausePort j.val (rawRead fakeClause ⟨n+1,y⟩)) (k+1)))
        (readBareShape (k+1) (gatherStar (rawRead fakeClause ⟨m+1,x'⟩,
          removeClausePort j.val (rawRead fakeClause ⟨n+1,y⟩)) (k+1)))
      rw [gatherFake l x y j,gatherFake l x' y j]
      exact gatherLeft (fun a=>(x a).1 l) (fun a=>(x' a).1 l)
        (fun a=>(y (j.succAbove a)).1 l) i (h.mask l) (fun a ha=>by rw [h.rest _ ha])

theorem ArmShift.own (h : ArmShift x x' i v) (y : Fin n → ClausePanel d)
    (j : Fin (m+1)) (r : Fin m) (hi : i=j.succAbove r) :
    OutAgrees ((true,r.val)::v) (armResult true x y j.val) (armResult true x' y j.val) := by
  intro s
  refine ⟨rfl,fake_bits x x' y h.hits true j.val j.isLt,?_⟩
  intro k
  rw [ite_eq_left rfl]
  constructor
  · change bareChildShape k.val (rawClauseAt j.val (rawRead fakeClause ⟨m+1,x⟩))=
        bareChildShape k.val (rawClauseAt j.val (rawRead fakeClause ⟨m+1,x'⟩))
    rw [rawFake k x j,rawFake k x' j,h.rest j (by rw [hi]; exact (Fin.succAbove_ne j r).symm)]
  · rcases k with ⟨_|k,hk⟩
    · exact .same _ _
    · let l : Fin (d+1) := ⟨k,by omega⟩
      change Censored (k+1) _
        (readBareShape (k+1) (gatherStar (rawRead fakeClause ⟨n,y⟩,
          removeClausePort j.val (rawRead fakeClause ⟨m+1,x⟩)) (k+1)))
        (readBareShape (k+1) (gatherStar (rawRead fakeClause ⟨n,y⟩,
          removeClausePort j.val (rawRead fakeClause ⟨m+1,x'⟩)) (k+1)))
      rw [gatherFake l y x j,gatherFake l y x' j]
      apply gatherRight (fun a=>(y a).1 l) (fun a=>(x (j.succAbove a)).1 l)
        (fun a=>(x' (j.succAbove a)).1 l) r
      · rw [← hi]; exact h.mask l
      · intro t ht
        rw [h.rest _ (by rw [hi]; exact (Fin.strictMono_succAbove j).injective.ne ht)]

#print axioms ArmShift.other
#print axioms ArmShift.own
end Response.SATModel.ReverseReport
