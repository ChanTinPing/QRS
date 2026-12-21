module

public import CriticalQueryTrueResidualSimplePathsActualMass
public import TerminalDegreeActualOldMass
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical
noncomputable section

/-- Pinning the last birth as an old label adds at most two exposed
tests. Every nonempty retained free set loses one test at its earliest
vertex; if no free vertex survives, at most one root to marker test
remains. The quotient loses at most a single p, not p². -/
theorem p3_old_marker_exposed_count {k : ℕ} (R : Finset (Fin k))
    (E : Finset (Fin k×Fin k)) (w : Fin k)
    (hw : ∀ v : Fin k,v≤w)
    (hOrd : ∀ e∈E,e.1<e.2) (hRow : ∀ v,#({e∈E | e.2=v})≤2)
    (hNoRootChild : ∀ e∈E,e.2∉R)
    (hAtMostOne : ∀ v,#({e∈E | e.2=v ∧ e.1∈R})≤1)
    (F : Finset (Fin k)) :
    (exposedTestEdges E (insert w R) F).card≤2*F.card+1 := by
  classical
  let X := exposedTestEdges E R F
  let Y := exposedTestEdges E (insert w R) F
  let d (v : Fin k) := #({e∈X | e.2=v})
  have hX (e) (he : e∈X) : e∈E ∧ e.1∈R∪F ∧ e.2∈R∪F := mem_filter.mp he
  have hY (e) (he : e∈Y) : e∈E ∧ e.1∈insert w R∪F ∧ e.2∈insert w R∪F := mem_filter.mp he
  have hNotW (e) (he : e∈E) : e.1≠w := fun h=>not_lt_of_ge (hw e.2) (h ▸ hOrd e he)
  have hFree (e) (he : e∈X) : e.2∈F :=
    (mem_union.mp (hX e he).2.2).resolve_left (hNoRootChild e (hX e he).1)
  have hCount : X.card=∑ v∈F,d v := card_eq_sum_card_fiberwise hFree
  have hD (v : Fin k) : d v≤2 :=
    (card_le_card (by intro e he; exact mem_filter.mpr ⟨(hX e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)).trans (hRow v)
  have hSplit : Y⊆X∪(E.filter fun e=>e.2=w) := by
    intro e he
    obtain ⟨hE,h1,h2⟩:=hY e he
    have h1' := hNotW e hE
    have hP : e.1∈R∪F := by
      simp only [mem_union,mem_insert] at h1 ⊢
      tauto
    by_cases h : e.2=w
    · exact mem_union_right _ (mem_filter.mpr ⟨hE,h⟩)
    · have hQ : e.2∈R∪F := by
        simp only [mem_union,mem_insert] at h2 ⊢
        tauto
      exact mem_union_left _ (mem_filter.mpr ⟨hE,hP,hQ⟩)
  by_cases hFn : F.Nonempty
  · let z := F.min' hFn
    have hz : z∈F := min'_mem _ _
    have hZ : d z≤1 := by
      have hS : {e∈X | e.2=z}⊆{e∈E | e.2=z ∧ e.1∈R} := by
        intro e he
        obtain ⟨hE,hE2⟩:=mem_filter.mp he
        refine mem_filter.mpr ⟨(hX e hE).1,hE2,?_⟩
        rcases mem_union.mp (hX e hE).2.1 with hh|hh
        · exact hh
        · have ht := hOrd e (hX e hE).1
          rw [hE2] at ht
          exact ((not_lt_of_ge (min'_le _ _ hh)) ht).elim
      exact (card_le_card hS).trans (hAtMostOne z)
    have hSum : X.card+1≤2*F.card := by
      have hS := sum_erase_add F d hz
      have hC := card_erase_add_one hz
      have hb : (∑ v∈F.erase z,d v)≤(F.erase z).card*2 := by
        calc
          _≤∑ _v∈F.erase z,2 := sum_le_sum (fun v _=>hD v)
          _=_ := by simp
      omega
    have hb := (card_le_card hSplit).trans (card_union_le _ _)
    have hw' := hRow w
    change Y.card≤_
    omega
  · have hF : F=∅ := not_nonempty_iff_eq_empty.mp hFn
    have hSub : Y⊆(E.filter fun e=>e.2=w ∧ e.1∈R) := by
      intro e he
      obtain ⟨he,hA,hB⟩:=hY e he
      have h1 := hNotW e he
      have h2 := hNoRootChild e he
      simp only [hF,union_empty,mem_insert] at hA hB
      exact mem_filter.mpr ⟨he,hB.resolve_right h2,hA.resolve_left h1⟩
    have hh := (card_le_card hSub).trans (hAtMostOne w)
    change Y.card≤2*F.card+1
    simpa only [hF,card_empty,mul_zero,zero_add] using hh

end
end JSP960.TerminalDegreeAdaptive.ManySpines

