module

public import CriticalQueryTrueResidualForestHarris
public import CriticalQueryTrueResidualForestRelativeJansonProduct
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]

theorem forest_bitfield_relative_janson (S : Finset I) (F : I→Finset X)
    (q : ℝ) (hp : 0≤q) (hq : q<1) (hF : ∀ i∈S,0<(F i).card) :
    let P := bitField q hp hq.le
    let A := fun i=>allPresent (F i)
    let J := ∑ i∈S,∑ j∈(S.erase i).filter (fun j=>¬Disjoint (F i) (F j)),
      q^(F i ∪ F j).card/(1-q^(F i).card)
    let M := ∏ i∈S,(1-q^(F i).card)
    M≤eventProb P (avoids A S) ∧ eventProb P (avoids A S)≤M*Real.exp J := by
  classical
  dsimp only
  let P : FiniteLaw (X→Bool) := bitField q hp hq.le
  let A := fun i=>allPresent (F i)
  let D := fun i=>(S.erase i).filter (fun j=>¬Disjoint (F i) (F j))
  have hA (i : I) : ∀ x y,forestBoolOrder x y→A i x→A i y :=
    fun x y h hx t ht=>h t (hx t ht)
  have hB (T : Finset I) : ∀ x y,forestBoolOrder x y→avoids A T y→avoids A T x :=
    fun x y h hy i hi hx=>hy i hi (hA i x y h hx)
  have hStrict (i : I) (hi : i∈S) : eventProb P (A i)<1 := by
    unfold P A
    rw [eventProb_all_present]
    exact pow_lt_one₀ hp hq (hF i hi).ne'
  have hI (i : I) (_hi : i∈S) (T : Finset I) (hT : T⊆S.erase i) :
      eventProb P (fun x=>A i x∧avoids A (T\D i) x)=eventProb P (A i)*eventProb P (avoids A (T\D i)) := by
    apply eventProb_disjoint_edge_families F i (T\D i) q hp hq.le
    intro j hj
    by_contra hn
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hT (mem_sdiff.mp hj).1,hn⟩)
  have hJ (i : I) (_hi : i∈S) (T : Finset I) (_hT : T⊆S.erase i) (j : I) (_hj : j∈D i) :
      eventProb P (fun x=>(A i x∧A j x)∧avoids A (T\D i) x) ≤
      eventProb P (fun x=>A i x∧A j x)*eventProb P (avoids A (T\D i)) :=
    forest_bitfield_event_negative_assoc q hp hq.le _ _
      (fun x y h hx=>⟨hA i x y h hx.1,hA j x y h hx.2⟩)
      (hB _)
  have hL (i : I) (_hi : i∈S) (T : Finset I) (_hT : T⊆S.erase i) :
      eventProb P (fun x=>A i x∧avoids A T x)≤eventProb P (A i)*eventProb P (avoids A T) :=
    forest_bitfield_event_negative_assoc q hp hq.le _ _ (hA i) (hB _)
  have HH := forest_janson_relative_product P A S D hStrict hI hJ hL
  dsimp only [P,A,D] at HH
  simp only [allPresent_and,eventProb_all_present,Finset.sum_div] at HH
  exact HH

#print axioms forest_bitfield_relative_janson
end
end JSP960.CriticalQuery.FixedSample
