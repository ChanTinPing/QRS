module

-- Source only. Coarse positive rows also keep the true endpoint count.
public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseLongMass
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators Classical
noncomputable section

/-- Rigid chart of any finite roster into extensions of one fixed
actual spoke. Each nonzero link contributes exactly D⁻¹.  No
second copy of the final endpoint appears in the count. -/
theorem adjacent_open_coarse_fixed_word_row {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] (L : ℕ)
    (A : Matrix I I ℝ) (u : I) (path : J→(Fin (L+1)→I))
    (hInj : Function.Injective path) (h0 : ∀ x,path x 0=u)
    {D B : ℝ} (hB : 0≤B) (_hD : D≠0)
    (hA : ∀ i j,0≤A i j) (hRow : ∀ i,∑ j,A i j≤2)
    (hStep : ∀ x (j : Fin L),A (path x j.castSucc) (path x j.succ)=D⁻¹)
    (f : J→ℝ) (hf : ∀ x,|f x|≤B*(D⁻¹)^L) :
    (∑ x,|f x|)≤B*2^L := by
  let g : J→(Fin L→I) := fun x j=>path x j.succ
  have hg : Function.Injective g := by
    intro x y h
    apply hInj
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact (h0 x).trans (h0 y).symm
    · exact congrFun h j
  let E : J↪(Fin L→I) := ⟨g,hg⟩
  let F (x : Fin L→I) := ∏ j : Fin L,effectiveWalkStep (fun _=>A) u x j 0
  have hF (x : J) : F (E x)=(D⁻¹)^L := by
    have hc : (Fin.cons (α:=fun _ : Fin (L+1)=>I) u (g x))=path x := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact (h0 x).symm
      · rfl
    unfold F effectiveWalkStep
    change (∏ j : Fin L,A ((Fin.cons (α:=fun _ : Fin (L+1)=>I) u (g x)) j.castSucc) (path x j.succ))=_
    rw [hc]
    simp only [hStep,prod_const,card_univ,Fintype.card_fin]
  have hFn (y : Fin L→I) : 0≤F y := by
    unfold F effectiveWalkStep
    exact prod_nonneg (fun _ _=>hA _ _)
  calc
    _ ≤ ∑ x : J,B*F (E x) := sum_le_sum fun x _=>by rw [hF]; exact hf x
    _ = B*(∑ y∈(univ : Finset J).map E,F y) := by rw [mul_sum,Finset.sum_map]
    _ ≤ B*(∑ y : Fin L→I,F y) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _=>hFn y)) hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (effective_proxy_coarse_open_word_mass A hA hRow L u) hB

/-- The other endpoint uses a genuinely reversed word, not a claimed
symmetry of its covariance. Only the bare physical link is symmetric. -/
theorem adjacent_open_coarse_last_word_row {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] (L : ℕ)
    (A : Matrix I I ℝ) (u : I) (path : J→(Fin (L+1)→I))
    (hInj : Function.Injective path) (hL : ∀ x,path x (Fin.last L)=u)
    {D B : ℝ} (hB : 0≤B) (hD : D≠0)
    (hA : ∀ i j,0≤A i j) (hRow : ∀ i,∑ j,A i j≤2) (hS : ∀ i j,A i j=A j i)
    (hStep : ∀ x (j : Fin L),A (path x j.castSucc) (path x j.succ)=D⁻¹)
    (f : J→ℝ) (hf : ∀ x,|f x|≤B*(D⁻¹)^L) :
    (∑ x,|f x|)≤B*2^L := by
  let p (x : J) (j : Fin (L+1)) := path x j.rev
  have h0 (x : J) : p x 0=u := by simpa only [p,Fin.rev_zero] using hL x
  have hp : Function.Injective p := by
    intro x y h
    apply hInj
    funext i
    simpa only [p,Fin.rev_rev] using congrFun h i.rev
  have hLetters (x : J) (j : Fin L) : A (p x j.castSucc) (p x j.succ)=D⁻¹ := by
    have h₁ : j.castSucc.rev=j.rev.succ := by
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
      omega
    have h₂ : j.succ.rev=j.rev.castSucc := by
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
      omega
    unfold p
    rw [h₁,h₂,hS]
    exact hStep x j.rev
  exact adjacent_open_coarse_fixed_word_row L A u p hp h0 hB hD hA hRow hLetters f hf

#print axioms adjacent_open_coarse_fixed_word_row
#print axioms adjacent_open_coarse_last_word_row
end
end JSP960.TrueFourCycle
