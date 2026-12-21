module

public import TerminalDegreeLongFullRoster
@[expose] public section

/-! The short route uses a single free seed vertex. In every nonempty
rooted quotient the first retained free vertex has only one eligible
earlier root as a parent, yielding the needed missing edge. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw
noncomputable section

theorem degree_short_rooted_indegree_deficit {k : ℕ} {u w : Fin k}
    (hu : ∀ v : Fin k,u≤v) (hw : ∀ v : Fin k,v≤w)
    (E : Finset (Fin k×Fin k)) (hOrd : ∀ e∈E,e.1<e.2)
    (hNoRoot : (u,w)∉E)
    (hDeg : ∀ v≠w, #({e∈E | e.2=v})≤2)
    {δ : ℕ} (hδ : δ≤1) (hMark : #({e∈E | e.2=w})≤2-δ)
    (F : Finset (Fin k)) (hF : F⊆univ \ ({u,w}:Finset (Fin k))) :
    (exposedTestEdges E ({u,w}:Finset (Fin k)) F).card≤2*F.card+1-δ := by
  classical
  let R : Finset (Fin k) := {u,w}
  let X := exposedTestEdges E R F
  let d (v : Fin k) := #({e∈X | e.2=v})
  have hOrdX (e) (he : e∈X) : e∈E ∧ e.1∈R∪F ∧ e.2∈R∪F := mem_filter.mp he
  have hU (e) (he : e∈X) : e.2≠u := by
    intro heq
    have h := hOrd e (hOrdX e he).1
    rw [heq] at h
    exact (not_lt_of_ge (hu e.1)) h
  have hFW : w∉F := by
    intro h
    exact (mem_sdiff.mp (hF h)).2 (by simp)
  have hMap (e) (he : e∈X) : e.2∈insert w F := by
    rcases mem_union.mp (hOrdX e he).2.2 with hr|hh
    · have hE : e.2=u ∨ e.2=w := by simpa [R] using hr
      exact mem_insert.mpr (Or.inl (hE.resolve_left (hU e he)))
    · exact mem_insert_of_mem hh
  have hCount : X.card=(∑ v∈F,d v)+d w := by
    rw [card_eq_sum_card_fiberwise hMap,sum_insert hFW,add_comm]
  have hBound (v : Fin k) : d v≤ #({e∈E | e.2=v}) :=
    card_le_card (by intro e he; exact mem_filter.mpr ⟨(hOrdX e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)
  have hM : d w≤2-δ := (hBound w).trans hMark
  change X.card≤_
  by_cases hFn : F.Nonempty
  · let z := F.min' hFn
    have hZF : z∈F := min'_mem _ _
    have hZ : d z≤1 := by
      have hOnly : {e∈X | e.2=z}⊆{(u,z)} := by
        intro e he
        obtain ⟨hX,hZ⟩:=mem_filter.mp he
        have heOrd := hOrd e (hOrdX e hX).1
        rw [hZ] at heOrd
        rcases mem_union.mp (hOrdX e hX).2.1 with hR|hFp
        · have hP : e.1=u ∨ e.1=w := by simpa [R] using hR
          have hNot : e.1≠w := fun h=> (not_lt_of_ge (hw z)) (h ▸ heOrd)
          exact mem_singleton.mpr (Prod.ext (hP.resolve_right hNot) hZ)
        · exact ((not_lt_of_ge (min'_le F e.1 hFp)) heOrd).elim
      simpa [d] using card_le_card hOnly
    have hSum (v : Fin k) (hv : v∈F.erase z) : d v≤2 :=
      (hBound v).trans (hDeg v (fun h=>hFW (h ▸ mem_of_mem_erase hv)))
    have hS : (∑ v∈F,d v)+1≤2*F.card := by
      have hB := sum_le_sum (fun v (hv : v∈F.erase z)=>hSum v hv)
      rw [sum_const,nsmul_eq_mul] at hB
      change (∑ v∈F.erase z,d v)≤(F.erase z).card*2 at hB
      have hL := sum_erase_add F d hZF
      have hC := card_erase_add_one hZF
      omega
    rw [hCount]
    omega
  · have hEmpty : F=∅ := not_nonempty_iff_eq_empty.mp hFn
    have h0 : X=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      have hh := hOrdX e he
      have heW : e.2=w := by simpa [hEmpty] using hMap e he
      have heU : e.1=u := by
        have h' : e.1∈R := by simpa [hEmpty] using hh.2.1
        have h'' : e.1=u ∨ e.1=w := by simpa [R] using h'
        exact h''.resolve_right (fun j=> (lt_irrefl w) (by simpa [j,heW] using hOrd e hh.1))
      have heq : e=(u,w) := Prod.ext heU heW
      exact hNoRoot (heq ▸ hh.1)
    rw [h0,hEmpty]
    simp

#print axioms degree_short_rooted_indegree_deficit
end
end JSP960.TerminalDegreeAdaptive
