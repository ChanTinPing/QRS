module

public import TerminalDegreeInternalCutCount
public import CriticalQueryTrueResidualSimplePathsManyEncodedDefect
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity.SameM
open TerminalInvariants
noncomputable section

/-- Two frozen anchors: the first retained free vertex has at most
one retained ordinary incoming edge. This pays the extra defect edge
even when the other marked vertex lies on the initial seed. -/
theorem path_short_internal_extra_quotient {k : ℕ} (R : Finset (Fin k))
    (E : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (hOrd : ∀ e∈E,e.1<e.2) (hRow : ∀ v,#({e∈E | e.2=v})≤2)
    (hNoRootChild : ∀ e∈E,e.2∉R)
    (hAtMostOne : ∀ v,#({e∈E | e.2=v ∧ e.1∈R})≤1)
    (hA : ¬(a.1∈R ∧ a.2∈R)) (F : Finset (Fin k)) :
    (exposedTestEdges (insert a E) R F).card≤2*F.card := by
  classical
  let X := exposedTestEdges E R F
  let d (v : Fin k) := #({e∈X | e.2=v})
  have hX (e) (he : e∈X) : e∈E ∧ e.1∈R∪F ∧ e.2∈R∪F := mem_filter.mp he
  have hFree (e) (he : e∈X) : e.2∈F :=
    (mem_union.mp (hX e he).2.2).resolve_left (hNoRootChild e (hX e he).1)
  have hCount : X.card=∑ v∈F,d v := card_eq_sum_card_fiberwise hFree
  have hD (v : Fin k) : d v≤2 :=
    (card_le_card (by intro e he; exact mem_filter.mpr ⟨(hX e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)).trans (hRow v)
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
    have hSum : (∑ v∈F,d v)+1≤2*F.card := by
      have hS := sum_erase_add F d hz
      have hC := card_erase_add_one hz
      have hb : (∑ v∈F.erase z,d v)≤(F.erase z).card*2 := by
        calc
          _≤∑ _v∈F.erase z,2 := sum_le_sum (fun v _=>hD v)
          _=_ := by simp
      omega
    have hY : exposedTestEdges (insert a E) R F⊆insert a X := by
      rw [exposedTestEdges,filter_insert]
      split
      · exact Subset.refl _
      · exact subset_insert _ _
    have hs := (card_le_card hY).trans (card_insert_le a X)
    omega
  · have hE0 : F=∅ := not_nonempty_iff_eq_empty.mp hFn
    have hNo : exposedTestEdges (insert a E) R F=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hB,h1,h2⟩:=mem_filter.mp he
      have hU1 : e.1∈R := by simpa [hE0] using h1
      have hU2 : e.2∈R := by simpa [hE0] using h2
      rcases mem_insert.mp hB with rfl|hq
      · exact hA ⟨hU1,hU2⟩
      · exact hNoRootChild e hq hU2
    simp [hNo]

theorem path_short_internal_cut_count {K k n ell : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (hOrd : ∀ e∈E,e.1<e.2) (ha : a.1<a.2) (haE : a∉E)
    (hRow : ∀ v,#({e∈E | e.2=v})≤2)
    (hNoRootChild : ∀ e∈E,e.2∉R)
    (hAtMostOne : ∀ v,#({e∈E | e.2=v ∧ e.1∈R})≤1)
    (hA : ¬(a.1∈R ∧ a.2∈R))
    (hE : E.card=2*ell+3) (hR : (univ \ R).card=ell+2) (ρ : Fin k→Fin n) :
    t4RootedTemplateCount R ρ (insert a E) g <
      (n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^ell*t4CutP n := by
  classical
  have hOri (e) (he : e∈insert a E) : e.1<e.2 := by
    rcases mem_insert.mp he with rfl|hh
    · exact ha
    · exact hOrd _ hh
  have hScale : ∀ F⊆univ \ R,(1:ℝ)≤t4RootedLocalScale n (t4CutP n) R (insert a E) F := by
    intro F _
    have hQ := path_short_internal_extra_quotient R E a hOrd hRow hNoRootChild hAtMostOne hA F
    have hh := degree_root_scale_deficit hn hp hp1 hD (show
      (exposedTestEdges (insert a E) R F).card≤2*F.card+0 by simpa using hQ)
    simp only [pow_zero,one_mul] at hh
    exact (one_le_pow₀ hD1).trans hh
  have h := t4_template_count_of_quotient_bound hCut hk one_pos hp.le R _ hOri ρ hScale
  have hExp : (insert a E).card=2*ell+4 := by rw [card_insert_of_not_mem haE,hE]
  rw [hR,hExp,div_one] at h
  refine h.trans_eq ?_
  rw [hD,mul_pow,←pow_mul,pow_add (n:ℝ) ell 2,pow_add (t4CutP n) (2*ell) 4]
  ring

end
end JSP960.TerminalDegreeAdaptive

