module

public import Response.Cube.Budget
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

abbrev Draw (X Y : Space) (f : X.Ω → Y.Ω) := MeasurePreserving f X.μ Y.μ

theorem turn (A B C : Space) :
    Draw (pair A (pair B C)) (pair B (pair A C)) (fun p => (p.2.1,p.1,p.2.2)) :=
  (measurePreserving_prodAssoc B.μ A.μ C.μ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id C.μ)).comp
      (measurePreserving_prodAssoc A.μ B.μ C.μ).symm)

theorem swapEnds (A B C : Space) :
    Draw (pair A (pair B (pair A C))) (pair A (pair B (pair A C)))
      (fun p => (p.2.2.1,p.2.1,p.1,p.2.2.2)) :=
  (turn B A (pair A C)).comp (((MeasurePreserving.id B.μ).prod (turn A A C)).comp
    (turn A B (pair A C)))

theorem swapDeep (A B C : Space) :
    Draw (pair A (pair B (pair C (pair A B)))) (pair A (pair B (pair C (pair A B))))
      (fun p => (p.2.2.2.1,p.2.1,p.2.2.1,p.1,p.2.2.2.2)) :=
  ((MeasurePreserving.id A.μ).prod (measurePreserving_prodAssoc B.μ C.μ (A.μ.prod B.μ))).comp
    ((swapEnds A (pair B C) B).comp ((MeasurePreserving.id A.μ).prod
      (measurePreserving_prodAssoc B.μ C.μ (A.μ.prod B.μ)).symm))

theorem pick (X : Space) {m : ℕ} (i : Fin (m+1)) :
    Draw (iid (m+1) X) (pair X (iid m X)) (fun x => (x i,fun j => x (i.succAbove j))) :=
  measurePreserving_piFinSuccAbove (fun _ => X.μ) i

theorem split3 (X : Space) (i : Fin 3) (flip : Bool) :
    Draw (iid 3 X) (pair X (pair X X)) (fun x => (x i,
      if flip then (x (i.succAbove 1),x (i.succAbove 0))
      else (x (i.succAbove 0),x (i.succAbove 1)))) := by
  have h : Draw (iid 3 X) (pair X (pair X X)) (fun x =>
      (x i,x (i.succAbove 0),x (i.succAbove 1))) :=
    ((MeasurePreserving.id X.μ).prod (measurePreserving_piFinTwo (fun _ => X.μ))).comp (pick X i)
  cases flip
  · exact h
  · exact ((MeasurePreserving.id X.μ).prod Measure.measurePreserving_swap).comp h


def side (i : Fin 3) (flip : Bool) := i.succAbove (if flip then 1 else 0)
def last (i : Fin 3) (flip : Bool) := i.succAbove (if flip then 0 else 1)

abbrev wings (Y : Space) := pair (timed Y) (timed Y)

/-- Move the maximum clock to the outside without permuting its
resource's own descendants. -/
def reorder (Y : Space) (i : Fin 3) (flip sib : Bool) (x : (iid 3 (timed Y)).Ω) :
    (timed (pair Y (wings Y))).Ω :=
  let c := x i
  let a := x (side i flip)
  let b := x (last i flip)
  if sib then (b.1,c.2,a,c.1,b.2) else (c.1,c.2,a,b)

theorem reorder_law (Y : Space) (i : Fin 3) (flip sib : Bool) :
    Draw (iid 3 (timed Y)) (timed (pair Y (wings Y))) (reorder Y i flip sib) := by
  have h : Draw (iid 3 (timed Y)) (timed (pair Y (wings Y))) (reorder Y i flip false) := by
    cases flip
    · exact (measurePreserving_prodAssoc uniform Y.μ (wings Y).μ).comp
        (split3 (timed Y) i false)
    · exact (measurePreserving_prodAssoc uniform Y.μ (wings Y).μ).comp
        (split3 (timed Y) i true)
  cases sib
  · exact h
  · exact (swapDeep coin Y (timed Y)).comp h

theorem gather (Y Z : Space) :
    Draw (pair (timed (pair Y (wings Y))) Z)
      (timed (pair Y (pair Z (wings Y))))
      (fun p => (p.1.1,p.1.2.1,p.2,p.1.2.2)) :=
  ((MeasurePreserving.id uniform).prod
    (((MeasurePreserving.id Y.μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc Y.μ (wings Y).μ Z.μ))).comp
    (measurePreserving_prodAssoc uniform (Y.μ.prod (wings Y).μ) Z.μ)

def extract {Y Z : Space} {m : ℕ} (g : Y.Ω → Z.Ω)
    (j : Fin (m+1)) (i : Fin 3) (flip sib : Bool) (x : (iid (m+1) (iid 3 (timed Y))).Ω) :=
  let q := reorder Y i flip sib (x j)
  (q.1,g q.2.1,(fun h => x (j.succAbove h)),q.2.2)

theorem extract_law {Y Z : Space} {g : Y.Ω → Z.Ω} (hg : Draw Y Z g)
    {m : ℕ} (j : Fin (m+1)) (i : Fin 3) (flip sib : Bool) :
    Draw (iid (m+1) (iid 3 (timed Y)))
      (timed (pair Z (pair (iid m (iid 3 (timed Y))) (wings Y))))
      (extract (Y:=Y) (Z:=Z) g j i flip sib) := by
  let W := iid m (iid 3 (timed Y))
  exact ((MeasurePreserving.id uniform).prod
    (hg.prod (MeasurePreserving.id (W.μ.prod (wings Y).μ)))).comp
    ((gather Y W).comp (((reorder_law Y i flip sib).prod (MeasurePreserving.id W.μ)).comp
      (pick (iid 3 (timed Y)) j)))

end Response.Cube.Ideal
