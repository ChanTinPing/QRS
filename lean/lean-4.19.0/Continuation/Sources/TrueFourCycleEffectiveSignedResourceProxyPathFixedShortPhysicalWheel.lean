module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeFiberRebaseFold
public import TrueFourCycleEffectiveShortOccupiedPathCount
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Every induced retained short word maps injectively to its
oriented physical wheel. Both ordered seed ends are recoverable
from the word, so the reindex pays no orientation multiplicity. -/
theorem effective_proxy_short_physical_fibre_wheel_injection
    {g : Graph} {D : ℝ} (k : ℕ) (hSort : ∀ e∈g.toFinset,e.1<e.2) :
    let X := Σ u : GraphVertex g,Σ ab : effectivePhysicalSpoke g u × effectivePhysicalSpoke g u,
      EffectiveProxyOccupiedWordFibre (D:=D) k u ab.1 ab.2 hSort
    Nonempty (X ↪ effectivePhysicalClosedPath g k D) := by
  classical
  intro X
  let wheel (x : X) : effectivePhysicalClosedPath g k D := by
    let p := x.2.2
    refine ⟨x.1,⟨p.val,?_⟩⟩
    intro j
    by_cases hj : j.val<k+2
    · let i : Fin (k+2) := ⟨j.val,hj⟩
      have hI : i.castSucc=j := Fin.ext rfl
      have hNext : rimNext i.castSucc=i.succ := by
        unfold rimNext
        rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega)]
        rfl
      rw [←hI,hNext]
      exact p.property.2.2.1 i
    · have hI : j=Fin.last (k+2) := Fin.ext (by
        have := j.isLt
        simp only [Fin.val_last]
        omega)
      have hNext : rimNext (Fin.last (k+2))=(0:Fin (k+3)) := by
        unfold rimNext
        rw [dite_eq_right (by simp)]
        rfl
      rw [hI,hNext]
      exact p.property.2.2.2.1
  refine ⟨⟨wheel,?_⟩⟩
  rintro ⟨u,⟨⟨x,y⟩,p⟩⟩ ⟨v,⟨⟨a,b⟩,r⟩⟩ h
  have hU := congrArg (fun w : effectivePhysicalClosedPath g k D=>w.1) h
  change u=v at hU
  subst v
  have hp : p.val=r.val := by
    have H := eq_of_heq (Sigma.ext_iff.mp h).2
    exact congrArg Subtype.val H
  have hX : x=a := p.property.1.symm.trans (congrArg (fun f=>f 0) hp |>.trans r.property.1)
  have hY : y=b := p.property.2.1.symm.trans
    (congrArg (fun f=>f (Fin.last (k+2))) hp |>.trans r.property.2.1)
  subst a
  subst b
  exact congrArg (fun q=> (⟨u,⟨(x,y),q⟩⟩ : X)) (Subtype.ext hp)

/-- Any fixed short induced closed-word score with uniform individual
bound is paid by the actual stopped wheel count, not by all words
of the same short length. -/
theorem effective_proxy_fixed_short_physical_wheel_fold
    {g : Graph} {D : ℝ} (N k : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (F : ∀ (u : GraphVertex g) (a b : effectivePhysicalSpoke g u),
      EffectiveProxyOccupiedWordFibre (D:=D) k u a b hSort→ℝ)
    {B : ℝ} (hB : 0≤B) (hF : ∀ u a b p,|F u a b p|≤B) :
    (∑ u : GraphVertex g,∑ a : effectivePhysicalSpoke g u,
      ∑ b : effectivePhysicalSpoke g u,
        ∑ p : EffectiveProxyOccupiedWordFibre (D:=D) k u a b hSort,|F u a b p|)≤
      effectiveCountOccupiedWheels N k g*B := by
  classical
  let X := Σ u : GraphVertex g,Σ ab : effectivePhysicalSpoke g u × effectivePhysicalSpoke g u,
      EffectiveProxyOccupiedWordFibre (D:=D) k u ab.1 ab.2 hSort
  obtain ⟨ι⟩ := effective_proxy_short_physical_fibre_wheel_injection (D:=D) k hSort
  let A (p : X) := |F p.1 p.2.1.1 p.2.1.2 p.2.2|
  have hCount : (Fintype.card X:ℝ)≤effectiveCountOccupiedWheels N k g :=
    (by exact_mod_cast Fintype.card_le_of_injective ι ι.injective : (Fintype.card X:ℝ)≤_).trans
      (effective_physical_closed_path_count_le_closed_wheels N k g D hSort hBound)
  calc
    _ = ∑ p : X,A p := by simp only [X,A,Fintype.sum_sigma,Fintype.sum_prod_type]
    _ ≤ ∑ _ : X,B := sum_le_sum fun _ _=>hF _ _ _ _
    _ = (Fintype.card X:ℝ)*B := by simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount hB

#print axioms effective_proxy_fixed_short_physical_wheel_fold
end
end JSP960.TrueFourCycle
