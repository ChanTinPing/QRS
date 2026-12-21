module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedFiniteSum
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The induced predicate on unrestricted matrix words is defined
only on simple ones. A repeated label cannot be charged again as a
distinct-label extra chord. -/
def effectiveProxyWordInduced
    {g : Graph} {L : ℕ} (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (p : Fin (L+1)→effectivePhysicalSpoke g u) :
    Prop :=
  ∃ h : Function.Injective p,
    let xs := effectiveProxyStarRecover g u hSort (⟨p,h⟩ : Fin (L+1)↪effectivePhysicalSpoke g u)
    within (conePathVertices u.val xs) g.toFinset⊆conePathCore u.val xs

set_option maxHeartbeats 6000000 in
/-- Erase the witness of injectivity after replacing the exact
physical word by a matrix word. The only extra filters are simple
and induced, with all real rim occupancies retained. -/
theorem effective_proxy_occupied_embedding_word_sum
    {L : ℕ} {g : Graph} {D : ℝ}
    (u : GraphVertex g) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (a b : effectivePhysicalSpoke g u)
    (F : (Fin (L+1)→effectivePhysicalSpoke g u)→ℝ) :
    let I := effectivePhysicalSpoke g u
    let R := {p : Fin (L+1)↪I //
      p 0=a ∧ p (Fin.last L)=b ∧
      (∀ j : Fin L,effectivePhysicalLink g u D (p j.castSucc) (p j.succ)≠0) ∧
      effectivePhysicalLink g u D (p (Fin.last L)) (p 0)≠0 ∧
      let xs := effectiveProxyStarRecover g u hSort p
      within (conePathVertices u.val xs) g.toFinset⊆conePathCore u.val xs}
    let P := {p : Fin (L+1)→I // p 0=a ∧ p (Fin.last L)=b}
    let S := (univ : Finset P).filter (fun p=>
      (∀ j : Fin L,effectivePhysicalLink g u D (p.val j.castSucc) (p.val j.succ)≠0) ∧
      effectivePhysicalLink g u D b a≠0 ∧
      effectiveProxyWordInduced u hSort p.val)
    (∑ r : R,F r.val) = ∑ p∈S,F p.val := by
  classical
  intro I R P S
  let toWord (r : R) : ↑S := by
    let p : P := ⟨r.val,r.property.1,r.property.2.1⟩
    refine ⟨p,mem_filter.mpr ⟨mem_univ _,r.property.2.2.1,?_,?_⟩⟩
    · have hClose := r.property.2.2.2.1
      rw [r.property.1,r.property.2.1] at hClose
      exact hClose
    · exact ⟨r.val.injective,r.property.2.2.2.2⟩
  have inj : Function.Injective toWord := by
    intro x y h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    exact congrArg (fun z : ↑S=>z.val.val j) h
  have surj : Function.Surjective toWord := by
    intro z
    obtain ⟨hR,hC,hI⟩ := (mem_filter.mp z.property).2
    obtain ⟨hi,hInd⟩ := hI
    let p : Fin (L+1)↪I := ⟨z.val.val,hi⟩
    have hc : effectivePhysicalLink g u D (p (Fin.last L)) (p 0)≠0 := by
      change effectivePhysicalLink g u D (z.val.val (Fin.last L)) (z.val.val 0)≠0
      rwa [z.val.property.1,z.val.property.2]
    refine ⟨⟨p,z.val.property.1,z.val.property.2,hR,hc,hInd⟩,?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  let e : R≃↑S := Equiv.ofBijective toWord ⟨inj,surj⟩
  calc
    _ = ∑ r : R,F (e r).val.val := rfl
    _ = ∑ p : ↑S,F p.val.val := e.sum_comp (fun p : ↑S=>F p.val.val)
    _ = _ := by
      change (∑ p∈S.attach,F p.val.val)=_
      exact sum_attach S (fun p : P=>F p.val)

#print axioms effective_proxy_occupied_embedding_word_sum
end
end JSP960.TrueFourCycle
