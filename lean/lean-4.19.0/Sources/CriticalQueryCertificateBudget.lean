module

public import CriticalQueryPhysicalActiveCharges
public import CriticalQueryOrderedNearTimes
@[expose] public section

/-!
# From finite collision certificates to the actual chronological budget
The first two tips carry their real times. Map each certificate once to
its time tuple, and then count the fiber by the actual binomial histogram.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def orderedTimeMap {K : ℕ} (color : V→Fin K) (v : V×V×V) : Times :=
  ((color v.1).val,(color v.2.1).val,(color v.2.2).val)

theorem physical_close_certificate_bound (K W : ℕ) (s : Finset V) (color : V→Fin K)
    (X : Finset (V×V×V)) (hX : X⊆physicalTriple s)
    (hClose : Set.MapsTo (orderedTimeMap color) ↑X ↑(orderedNearTimes K W)) :
    X.card≤27*(∑ u∈orderedNearTimes K W, ∏ j : Fin K,
      ((colorClass color s j).card.choose (tripleMultiplicity u.1 u.2.1 u.2.2 j.val))) := by
  have hstep (u : Times) (hu : u∈orderedNearTimes K W) :
      (X.filter (fun x=>orderedTimeMap color x=u)).card ≤ 27*(∏ j : Fin K,
        ((colorClass color s j).card.choose (tripleMultiplicity u.1 u.2.1 u.2.2 j.val))) := by
    obtain ⟨ha,hb,hc,_,_⟩ := (orderedNearTimes_mem K W u).mp hu
    let a : Fin K := ⟨u.1,ha⟩
    let b : Fin K := ⟨u.2.1,hb⟩
    let c : Fin K := ⟨u.2.2,hc⟩
    have hi : (X.filter (fun x=>orderedTimeMap color x=u))⊆orderedAtTimes s color (a,b,c) := by
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      unfold orderedTimeMap at he
      obtain ⟨h1,h23⟩ := Prod.mk.inj he
      obtain ⟨h2,h3⟩ := Prod.mk.inj h23
      exact mem_filter.mpr ⟨hX hm,Fin.ext h1,Fin.ext h2,Fin.ext h3⟩
    apply (card_le_card hi).trans
    have he (j : Fin K) : tripleHist (a,b,c) j=tripleMultiplicity u.1 u.2.1 u.2.2 j.val := by
      unfold tripleHist tripleMultiplicity
      have h1 : j=a ↔ j.val=u.1 := ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
      have h2 : j=b ↔ j.val=u.2.1 := ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
      have h3 : j=c ↔ j.val=u.2.2 := ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
      simp only [h1,h2,h3]
    simpa only [he] using ordered_fixed_histogram_bound s color (a,b,c)
  rw [card_eq_sum_card_fiberwise (f := orderedTimeMap color) hClose, mul_sum]
  exact sum_le_sum hstep

variable {Z : Type*}

theorem real_certificate_count_le (K W : ℕ) (s : Finset V) (color : V→Fin K)
    (X : Finset (V×V×V)) (hX : X⊆physicalTriple s)
    (hClose : Set.MapsTo (orderedTimeMap color) ↑X ↑(orderedNearTimes K W))
    (inc : List Z→Z→ℕ) (hs : List Z) (traj : Path Z K)
    (hBirth : ∀ j : Fin K,(colorClass color s j).card=birthsOnPath inc K hs traj j) :
    (X.card:ℝ) ≤ 27*(∑ u∈orderedNearTimes K W,
      timedChooseProduct inc (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs traj) := by
  have h := physical_close_certificate_bound K W s color X hX hClose
  simp only [hBirth] at h
  have h' := (Nat.cast_le (α:=ℝ)).2 h
  push_cast at h'
  simpa only [timedChooseProduct_as_prod,zero_add] using h'

#print axioms physical_close_certificate_bound
#print axioms real_certificate_count_le
end
end JSP960.CriticalQuery.FixedSample
