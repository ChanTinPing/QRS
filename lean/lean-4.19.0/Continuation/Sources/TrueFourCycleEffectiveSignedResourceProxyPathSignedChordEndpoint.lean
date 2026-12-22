module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordCharge
public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortPhysicalWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- A simple word with a real closing link and all consecutive live
rims is charged exactly once to the existing noninduced wheel
carrier. Endpoint data and the anchor are recoverable from the
closed word, so there is no factor |V| from this change of roster. -/
theorem effective_proxy_signed_chord_endpoint
    {g : Graph} {D : ℝ} (u : GraphVertex g) (k : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) :
    let I := effectivePhysicalSpoke g u
    let L := k+2
    let A := effectivePhysicalLink g u D
    let Y := Σ xy : I×I,{w : Fin (L+1)→I //
      w 0=xy.1 ∧ w (Fin.last L)=xy.2 ∧ Function.Injective w ∧
      (∀ j : Fin L,A (w j.castSucc) (w j.succ)≠0) ∧ A xy.2 xy.1≠0 ∧
      ¬effectiveProxyWordInduced u hSort w}
    ∃ e : Y ↪ EffectiveProxyNoninducedOccupiedWord g k D hSort,
      ∀ z,(e z).val.1=u ∧
        HEq (fun j=>(e z).val.2.val j) z.2.val := by
  classical
  intro I L A Y
  let f (z : Y) : EffectiveProxyNoninducedOccupiedWord g k D hSort := by
    let w := z.2
    let p : Fin (L+1)↪I := ⟨w.val,w.property.2.2.1⟩
    refine ⟨⟨u,⟨p,?_⟩⟩,w.property.2.2.2.2.2⟩
    intro j
    by_cases hj : j.val<L
    · let i : Fin L := ⟨j.val,hj⟩
      have hI : i.castSucc=j := Fin.ext rfl
      have hNext : rimNext i.castSucc=i.succ := by
        unfold rimNext
        rw [dite_eq_left (by have := i.isLt;omega)]; rfl
      rw [←hI,hNext]
      exact w.property.2.2.2.1 i
    · have hI : j=Fin.last L := Fin.ext (by
        have := j.isLt
        simp only [Fin.val_last]
        omega)
      have hNext : rimNext (Fin.last L)=(0:Fin (L+1)) := by
        unfold rimNext
        rw [dite_eq_right (by simp [L])]; rfl
      rw [hI,hNext]
      change A (w.val (Fin.last L)) (w.val 0) ≠ 0
      rw [w.property.1,w.property.2.1]
      exact w.property.2.2.2.2.1
  have hf : Function.Injective f := by
    rintro ⟨⟨x,y⟩,p⟩ ⟨⟨a,b⟩,q⟩ h
    have hC := eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2
    have hEq : p.val=q.val := by
      exact congrArg (fun z : {x : Fin (L+1)↪I //
        ∀ j : Fin (L+1),A (x j) (x (rimNext j))≠0}=>(z.val : Fin (L+1)→I)) hC
    have hX : x=a := p.property.1.symm.trans ((congrFun hEq 0).trans q.property.1)
    have hY : y=b := p.property.2.1.symm.trans ((congrFun hEq (Fin.last L)).trans q.property.2.1)
    subst a
    subst b
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hEq))
  refine ⟨⟨f,hf⟩,?_⟩
  intro z
  exact ⟨rfl,HEq.rfl⟩

#print axioms effective_proxy_signed_chord_endpoint
end
end JSP960.TrueFourCycle
