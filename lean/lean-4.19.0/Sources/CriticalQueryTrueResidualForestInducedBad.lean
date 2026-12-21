module

public import CriticalQueryTrueResidualForestLabelingFilter
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

def forestLabelUsed : (t : ForestShape)→ForestLabeling X t→Finset X
  | .nil, _ => ∅
  | .cons c s, (x,a,b) => insert x (forestLabelUsed c a ∪ forestLabelUsed s b)

theorem forest_label_used_card (t : ForestShape) (a : ForestLabeling X t) :
    (forestLabelUsed t a).card≤t.mass := by
  induction t with
  | nil => simp [forestLabelUsed,ForestShape.mass]
  | cons c s hc hs =>
    rcases a with ⟨x,a,b⟩
    change (insert x (forestLabelUsed c a ∪ forestLabelUsed s b)).card≤1+c.mass+s.mass
    have HU := card_union_le (forestLabelUsed c a) (forestLabelUsed s b)
    have HI := card_insert_le x (forestLabelUsed c a ∪ forestLabelUsed s b)
    have HA := hc a
    have HB := hs b
    omega

def forestParentOld (S : Finset X) (p : Option X) : Finset X := p.elim S (fun x=>S.erase x)

def forestLocalObstruction (G : SimpleGraph X) (p : Option X) (S : Finset X) (x : X) : Prop :=
  ∃ z ∈ forestParentOld S p,x=z ∨ G.Adj z x

def forestBad (G : SimpleGraph X) : (t : ForestShape)→Option X→Finset X→ForestLabeling X t→Prop
  | .nil, _, _, _ => False
  | .cons c s, p, S, (x,a,b) => forestLocalObstruction G p S x ∨
      forestBad G c (some x) (insert x S) a ∨
      forestBad G s p (insert x (S ∪ forestLabelUsed c a)) b

def forestBadCount (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (S : Finset X) : ℝ := by
  classical
  exact (((forestLabelings H G t p).filter (forestBad G t p S)).card:ℝ)

def forestFirstBadCount (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (S : Finset X) : ℝ := by
  classical
  exact (((forestLabelings H G (.cons c s) p).filter
    (fun a=>forestLocalObstruction G p S (forestLabelRoot a))).card:ℝ)

end
end JSP960.CriticalQuery.FixedSample
