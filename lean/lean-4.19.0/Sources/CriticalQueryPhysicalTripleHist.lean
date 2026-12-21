module

public import CriticalQueryNearTimeTriples
public import CriticalQueryFixedSampleColors
@[expose] public section

/-!
# Counting physical triple certificates by their time histogram
Distinct physical labels must remain distinct even when some of the birth
times agree. Each group has the product-of-binomial-coefficients bound:
there are at most 27 ordered representatives of a three-label subset.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]

def physicalTriple (s : Finset V) : Finset (V×V×V) :=
  (s ×ˢ (s ×ˢ s)).filter (fun u => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2)

def tripleSet [DecidableEq V] (u : V×V×V) : Finset V := {u.1,u.2.1,u.2.2}

def tripleHist (u : J×J×J) (j : J) : ℕ :=
  (if j=u.1 then 1 else 0)+(if j=u.2.1 then 1 else 0)+(if j=u.2.2 then 1 else 0)

def orderedAtTimes (s : Finset V) (color : V→J) (u : J×J×J) : Finset (V×V×V) :=
  (physicalTriple s).filter (fun v => color v.1=u.1 ∧ color v.2.1=u.2.1 ∧ color v.2.2=u.2.2)

theorem tripleHist_total (u : J×J×J) : ∑ j,tripleHist u j=3 := by
  simp [tripleHist,sum_add_distrib]

theorem tripleSet_subset {s : Finset V} {v : V×V×V} (hv : v∈physicalTriple s) :
    tripleSet v⊆s := by
  obtain ⟨hx,hy,hz⟩ := by simpa [physicalTriple,and_assoc] using (mem_filter.mp hv).1
  intro a ha
  simp only [tripleSet,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

theorem tripleSet_card {s : Finset V} {v : V×V×V} (hv : v∈physicalTriple s) :
    (tripleSet v).card=3 := by
  obtain ⟨hxy,hxz,hyz⟩ := (mem_filter.mp hv).2
  simp [tripleSet,card_insert_of_not_mem,hxy,hxz,hyz]

theorem ordered_to_histogram (s : Finset V) (color : V→J) (u : J×J×J) (v : V×V×V)
    (hv : v∈orderedAtTimes s color u) :
    tripleSet v∈colorSlice color s 3 (tripleHist u) := by
  obtain ⟨hp,hx,hy,hz⟩ := mem_filter.mp hv
  obtain ⟨hxy,hxz,hyz⟩ := (mem_filter.mp hp).2
  refine mem_colorSlice.mpr ⟨tripleSet_subset hp,tripleSet_card hp,?_⟩
  intro j
  simp only [colorClass,tripleSet,tripleHist,Finset.filter_insert,Finset.filter_singleton,
    hx,hy,hz]
  have ex' : u.1=j ↔ j=u.1 := eq_comm
  have ey' : u.2.1=j ↔ j=u.2.1 := eq_comm
  have ez' : u.2.2=j ↔ j=u.2.2 := eq_comm
  simp only [ex',ey',ez']
  split_ifs <;> simp [card_insert_of_not_mem,hxy,hxz,hyz]

theorem ordered_fixed_histogram_bound (s : Finset V) (color : V→J) (u : J×J×J) :
    (orderedAtTimes s color u).card≤
      27*(∏ j,(colorClass color s j).card.choose (tripleHist u j)) := by
  let C := colorSlice color s 3 (tripleHist u)
  let A := orderedAtTimes s color u
  have hm : Set.MapsTo tripleSet ↑A ↑C := fun v hv => ordered_to_histogram s color u v hv
  rw [← card_colorSlice color s 3 (tripleHist u) (tripleHist_total u)]
  change A.card≤27*C.card
  rw [card_eq_sum_card_fiberwise (f := tripleSet) hm]
  have hh (t : Finset V) (ht : t∈C) :
      (A.filter (fun v=>tripleSet v=t)).card≤27 := by
    have he : (A.filter (fun v=>tripleSet v=t))⊆(t ×ˢ (t ×ˢ t)) := by
      intro v hv
      have hV : tripleSet v=t := (mem_filter.mp hv).2
      rw [← hV]
      simp [tripleSet]
    refine (card_le_card he).trans ?_
    rw [card_product,card_product,(mem_colorSlice.mp ht).2.1]
  calc
    _ ≤ ∑ t∈C,27 := sum_le_sum hh
    _ = _ := by simp [Nat.mul_comm]

#print axioms ordered_to_histogram
#print axioms ordered_fixed_histogram_bound
end JSP960.CriticalQuery.FixedSample
