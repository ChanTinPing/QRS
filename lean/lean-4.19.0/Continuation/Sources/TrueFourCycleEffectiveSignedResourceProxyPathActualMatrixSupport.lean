module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualPrivateGradientAlias
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology Matrix
noncomputable section

def effectiveProxyLiveScalarMatrix {n : ℕ} (g : Graph)
    (d : CutEdge g → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun u v => if H : u ≠ v ∧ canonicalEdge u.val v.val ∈ g then
    d ⟨canonicalEdge u.val v.val, List.mem_toFinset.mpr H.2⟩ else 0

theorem effective_proxy_conditional_edge_absent {n : ℕ}
    (h : PrefixTrace (lowerCommonSteps n)) (e : ℕ × ℕ) (he : e ∉ rawProxyHost n h) :
    mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
      (fun w => pind (e ∈ suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) = 0 := by
  unfold mean
  refine sum_eq_zero fun w hw => ?_
  have hN : e ∉ suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w :=
    fun E => he (mem_of_mem_scan _ _ E)
  simp [pind,hN]

/-- A canonical prefix resource has exactly two off-diagonal orientations. -/
theorem effective_proxy_live_scalar_matrix_sum {n : ℕ} (g : Graph)
    (d : CutEdge g → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hs : ∀ e∈g.toFinset, e.1 < e.2) (hb : ∀ e∈g.toFinset, e.2 < n) :
    (∑ i : Fin n, ∑ j : Fin n, f (effectiveProxyLiveScalarMatrix g d i j)) =
      2 * (∑ e : CutEdge g, f (d e)) := by
  classical
  let P := (Fin n) × (Fin n)
  let M : P → ℝ := fun p => f (effectiveProxyLiveScalarMatrix g d p.1 p.2)
  let a (e : CutEdge g) : P :=
    (⟨e.val.1,(hs e.val e.property).trans (hb e.val e.property)⟩,⟨e.val.2,hb e.val e.property⟩)
  have ha : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p : P => p.1.val) h) (congrArg (fun p : P => p.2.val) h)
  let E : Finset P := univ.map ⟨a,ha⟩
  let σ := (Equiv.prodComm (Fin n) (Fin n)).toEmbedding
  have hA (e : CutEdge g) : M (a e) = f (d e) := by
    have hlt := hs e.val e.property
    have hne : (a e).1 ≠ (a e).2 := fun H => hlt.ne (congrArg Fin.val H)
    have hcan : canonicalEdge (a e).1.val (a e).2.val = e.val := by
      change canonicalEdge e.val.1 e.val.2 = e.val
      simp [canonicalEdge,min_eq_left hlt.le,max_eq_right hlt.le]
    have H : (a e).1 ≠ (a e).2 ∧ canonicalEdge (a e).1.val (a e).2.val ∈ g :=
      ⟨hne,hcan.symm ▸ List.mem_toFinset.mp e.property⟩
    unfold M effectiveProxyLiveScalarMatrix
    rw [dite_eq_left H]
    apply congrArg f
    apply congrArg d
    apply Subtype.ext
    exact hcan
  have hM (i j : Fin n) : M (j,i) = M (i,j) := by
    have hEdge : canonicalEdge j.val i.val = canonicalEdge i.val j.val := by
      simp only [canonicalEdge, min_comm j.val i.val, max_comm j.val i.val]
    unfold M effectiveProxyLiveScalarMatrix
    by_cases h : i ≠ j ∧ canonicalEdge i.val j.val ∈ g
    · have h' : j ≠ i ∧ canonicalEdge j.val i.val ∈ g := ⟨Ne.symm h.1, hEdge.symm ▸ h.2⟩
      rw [dite_eq_left h', dite_eq_left h]
      exact congrArg (fun e => f (d e)) (Subtype.ext hEdge)
    · have h' : ¬(j ≠ i ∧ canonicalEdge j.val i.val ∈ g) := fun H =>
        h ⟨Ne.symm H.1, hEdge ▸ H.2⟩
      rw [dite_eq_right h', dite_eq_right h]
  have hDisj : Disjoint E (E.map σ) := by
    apply disjoint_left.mpr
    intro p hp hσ
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    obtain ⟨p,hp,hp_eq⟩ := mem_map.mp hσ
    obtain ⟨y,_,rfl⟩ := mem_map.mp hp
    have hxy₁ : y.val.2 = x.val.1 := congrArg (fun p : P => p.1.val) hp_eq
    have hxy₂ : y.val.1 = x.val.2 := congrArg (fun p : P => p.2.val) hp_eq
    exact not_le_of_gt (hs x.val x.property) (by simpa [hxy₁,hxy₂] using (hs y.val y.property).le)
  have hOutside (p : P) (hp : p ∉ E ∪ E.map σ) : M p = 0 := by
    obtain ⟨i,j⟩ := p
    by_cases H : i ≠ j ∧ canonicalEdge i.val j.val ∈ g
    · let e : CutEdge g := ⟨canonicalEdge i.val j.val,List.mem_toFinset.mpr H.2⟩
      have hne : i.val ≠ j.val := fun hh => H.1 (Fin.ext hh)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have HE : a e = (i,j) := by
          apply Prod.ext <;> apply Fin.ext <;>
            simp [a,e,canonicalEdge,min_eq_left hlt.le,max_eq_right hlt.le]
        exact False.elim (hp (mem_union_left _ (mem_map.mpr ⟨e,mem_univ _,HE⟩)))
      · have HE : σ (a e) = (i,j) := by
          apply Prod.ext <;> apply Fin.ext <;>
            simp [σ,a,e,canonicalEdge,min_eq_right hlt.le,max_eq_left hlt.le]
        exact False.elim (hp (mem_union_right _ (mem_map.mpr
          ⟨a e,mem_map.mpr ⟨e,mem_univ _,rfl⟩,HE⟩)))
    · simpa only [M,effectiveProxyLiveScalarMatrix,dite_eq_right H] using hf
  have hE : (∑ p∈E, M p) = ∑ e : CutEdge g, f (d e) := by
    unfold E
    rw [sum_map]
    exact sum_congr rfl fun e _ => hA e
  rw [←Fintype.sum_prod_type M]
  change (∑ p : P,M p) = _
  rw [←sum_subset (subset_univ (E ∪ E.map σ)) (fun p _ hp => hOutside p hp),
    sum_union hDisj, Finset.sum_map E σ M]
  have hEq : (∑ p∈E,M (σ p)) = ∑ p∈E,M p :=
    sum_congr rfl fun p _ => hM p.1 p.2
  rw [hEq,hE]
  ring

end
end JSP960.TrueFourCycle
