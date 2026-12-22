module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedInjectiveWords
public import TrueFourCycleEffectiveOccupiedChordWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

private theorem effective_proxy_cone_core_cycle_rim {k : ℕ} (v : ℕ)
    (xs : Fin (k+3)↪ℕ) (i : Fin (k+3)) :
    edge (xs i) (xs (rimNext i))∈conePathCore v xs := by
  by_cases h : i.val+1<k+3
  · let j : Fin (k+2) := ⟨i.val,by omega⟩
    have hi : j.castSucc=i := Fin.ext rfl
    have hr : rimNext i=j.succ := by unfold rimNext; rw [dite_eq_left h]; rfl
    rw [hr,←hi]
    exact mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  · have hi : i=Fin.last (k+2) := Fin.ext (by have := i.isLt; simp; omega)
    have hr : rimNext i=(0:Fin (k+3)) := by unfold rimNext; rw [dite_eq_right h]; rfl
    rw [hr,hi,edge_comm]
    exact mem_insert_self _ _

set_option maxHeartbeats 8500000 in
/-- Every simple occupied physical word that fails inducedness
has a genuinely occupied additional rim chord. A hub edge is a
spoke, and a consecutive rim (including the closing rim) is
already tested, so neither can witness non-inducedness. -/
theorem effective_proxy_actual_noninduced_closed_word_chord
    (N k : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<N)
    (z : effectivePhysicalClosedPath g k D)
    (hBad : ¬effectiveProxyWordInduced z.1 hSort z.2.val) :
    ∃ c : effectiveRimChordIndex k,
        effectiveRimChord (effectivePhysicalClosedPathWheel N k g D hSort hN z,c)∈g := by
  classical
  let v := z.1.val
  let xs := effectiveProxyStarRecover g z.1 hSort z.2.val
  have hS : ¬within (conePathVertices v xs) g.toFinset⊆conePathCore v xs :=
    fun hs=>hBad ⟨z.2.val.injective,hs⟩
  change ¬ (∀ e∈within (conePathVertices v xs) g.toFinset,e∈conePathCore v xs) at hS
  push Not at hS
  obtain ⟨e,he,hn⟩ := hS
  obtain ⟨hG,ha,hb⟩ := mem_filter.mp he
  have hlt := hSort e hG
  have hEq : edge e.1 e.2=e := Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)
  have hSpoke (i : Fin (k+3)) : edge v (xs i)∈conePathCore v xs :=
    mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have hv₁ : e.1≠v := by
    intro H
    have hv₂ : e.2≠v := by omega
    have h := (mem_insert.mp hb).resolve_left hv₂
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact hn (by simpa only [hi,←H,hEq] using hSpoke i)
  have hv₂ : e.2≠v := by
    intro H
    have h := (mem_insert.mp ha).resolve_left hv₁
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have hE := hSpoke i
    rw [hi,←H,edge_comm,hEq] at hE
    rw [H] at hE
    exact hn hE
  obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_insert.mp ha).resolve_left hv₁)
  obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_insert.mp hb).resolve_left hv₂)
  have hij : i≠j := by
    intro h
    exact hlt.ne (hi.symm.trans ((congrArg xs h).trans hj))
  have hNext : rimNext i≠j := by
    intro h
    have hR := effective_proxy_cone_core_cycle_rim v xs i
    rw [h,hi,hj,hEq] at hR
    exact hn hR
  have hNext' : rimNext j≠i := by
    intro h
    have hR := effective_proxy_cone_core_cycle_rim v xs j
    rw [h,hj,hi,edge_comm,hEq] at hR
    exact hn hR
  let c : effectiveRimChordIndex k := ⟨(i,j),hij,hNext,hNext'⟩
  refine ⟨c,List.mem_toFinset.mp ?_⟩
  change edge (xs i) (xs j)∈g.toFinset
  rwa [hi,hj,hEq]

#print axioms effective_proxy_actual_noninduced_closed_word_chord
end
end JSP960.TrueFourCycle
