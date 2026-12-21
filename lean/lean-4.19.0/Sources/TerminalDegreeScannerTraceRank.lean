module

public import BookSingleSurvivalVisits
public import TerminalDegreeGridEventTransfer
@[expose] public section

/-!
# Complete eager visit and read tapes depend only on the clock order

The tape contains the eager reads even for a candidate which is never
entered. Hence any first-repeat, old-mark or visit-cap cut defined from
that tape also depends only on the ordering. This is stronger than
comparison equivalence of the bare root answer.
-/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.Catalog
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section
variable {O V W : Type*} [LinearOrder V] [LinearOrder W]

theorem ordered_degree_visits_compare
    (x : O→V) (y : O→W) (t : V) (s : W) (hCut : ∀ o,x o<t ↔ y o<s)
    (call : O→V→List (Event O)×Bool) (other : O→W→List (Event O)×Bool)
    (hCall : ∀ o,call o (x o)=other o (y o))
    (ord : List (O×V)) (hOcc : ∀ q∈ord,q.2=x q.1) :
    orderedVisits call t ord =
      orderedVisits other s (ord.map fun q=>(q.1,y q.1)) := by
  induction ord with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨o,v⟩
    have hv := hOcc (o,v) List.mem_cons_self
    change v=x o at hv
    subst v
    have hRest := ih (fun q hq=>hOcc q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,orderedVisits,hCut o,hCall o,hRest]

theorem scanner_degree_sorted_compare
    (x : O→V) (y : O→W) (hOrd : ∀ o p,x o<x p↔y o<y p)
    (os : List O) :
    (((os.map (fun o=>(o,x o))).mergeSort (fun p q=>decide (p.2≤q.2))).map (fun p=>(p.1,y p.1))) =
      (os.map (fun o=>(o,y o))).mergeSort (fun p q=>decide (p.2≤q.2)) := by
  rw [List.map_mergeSort (s:=fun p q : O×W=>decide (p.2≤q.2))]
  · simp only [List.map_map,Function.comp_def]
  · intro p hp q hq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hq
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact not_lt.symm.trans ((not_congr (hOrd j i)).trans not_lt)

theorem scanner_degree_visits_comparison
    (children : O→List O) (x : O→V) (y : O→W)
    (hOrd : ∀ o p,x o<x p↔y o<y p) (fuel : ℕ)
    (t : V) (s : W) (hCut : ∀ o,x o<t ↔ y o<s) (os : List O) :
    scannerVisits children x fuel t os= scannerVisits children y fuel s os := by
  induction fuel generalizing t s os with
  | zero => rfl
  | succ n ih =>
    let ord := ((os.map (fun o=>(o,x o))).mergeSort (fun p q=>decide (p.2≤q.2)))
    have hoc (p : O×V) (hp : p∈ord) : p.2=x p.1 := by
      have hP := List.mergeSort_perm (os.map (fun o=>(o,x o))) (fun p q=>decide (p.2≤q.2))
      obtain ⟨o,_,rfl⟩:=List.mem_map.mp (hP.mem_iff.mp hp)
      rfl
    have hcmp := ordered_degree_visits_compare x y t s hCut
      (fun o v=>scannerVisits children x n v (children o))
      (fun o v=>scannerVisits children y n v (children o))
      (fun o=>ih (x o) (y o) (fun p=>hOrd p o) (children o)) ord hoc
    have hsort := scanner_degree_sorted_compare x y hOrd os
    change ord.map (fun p=>(p.1,y p.1))=_ at hsort
    rw [hsort] at hcmp
    exact congrArg (fun z : List (Event O)×Bool => (os.map Event.read++z.1,z.2)) hcmp

theorem canonical_degree_visits_comparison {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (c : Call R g os L) (x : Address R g os L→V) (y : Address R g os L→W)
    (hOrd : ∀ o p,x o<x p↔y o<y p) (fuel : ℕ) (t : V) (s : W)
    (hCut : ∀ o,x o<t ↔ y o<s) :
    canonicalVisits c fuel t x=canonicalVisits c fuel s y :=
  scanner_degree_visits_comparison _ x y hOrd fuel t s hCut _

#print axioms canonical_degree_visits_comparison
end
end JSP960.TerminalDegreeAdaptive
