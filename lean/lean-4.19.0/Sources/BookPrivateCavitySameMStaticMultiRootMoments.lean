module

public import BookPrivateCavitySameMStaticMultiRootProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

noncomputable def pairColourE (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (f : (Bool→V→Bool)→ℝ) : ℝ :=
  (∑ q : Bool→V→Bool,pairColourIndicator A r₀ q p*f q)/
    (∑ q : Bool→V→Bool,pairColourIndicator A r₀ q p)

noncomputable def jointColourE (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (f : (I→Bool→V→Bool)→ℝ) : ℝ :=
  (∑ r : I→Bool→V→Bool,jointColourIndicator A r₀ r p*f r)/
    (∑ r : I→Bool→V→Bool,jointColourIndicator A r₀ r p)

theorem pairColourE_one (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h0 : colourPairAllowed A r₀ r₀ p) :
    pairColourE A r₀ p (fun _=>1)=1 := by
  have h (q : Bool→V→Bool) : 0≤pairColourIndicator A r₀ q p := by
    unfold pairColourIndicator
    split <;> norm_num
  have ha : 1≤∑ q : Bool→V→Bool,pairColourIndicator A r₀ q p := by
    have hR : pairColourIndicator A r₀ r₀ p=1 := by simp [pairColourIndicator,h0]
    rw [←hR]
    exact Finset.single_le_sum (fun i _ =>h i) (Finset.mem_univ _)
  unfold pairColourE
  simp only [mul_one]
  exact div_self (by linarith)

theorem jointColour_expectation_product (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (w : I→(Bool→V→Bool)→ℝ) :
    jointColourE A r₀ p (fun r=>∏ i,w i (r i))=
      ∏ i,pairColourE A (r₀ i) p (w i) :=
  jointColour_normalized_moments A r₀ p hA w

theorem jointColour_one_moment (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h0 : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (i : I) (f : (Bool→V→Bool)→ℝ) :
    jointColourE A r₀ p (fun r=>f (r i)) =pairColourE A (r₀ i) p f := by
  let w : I→(Bool→V→Bool)→ℝ := fun j q=>if j=i then f q else 1
  have hW : (fun r : I→Bool→V→Bool=>f (r i))=(fun r=>∏ j,w j (r j)) := by
    funext r
    symm
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _ hj
      simp [w,hj]
    · simp
  rw [hW,jointColour_expectation_product A r₀ p hA w,Finset.prod_eq_single i]
  · simp [w]
  · intro j _ hj
    simpa [w,hj] using pairColourE_one A (r₀ j) p (h0 j)
  · simp

theorem jointColour_two_moments (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h0 : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (i j : I) (hij : i≠j) (f g : (Bool→V→Bool)→ℝ) :
    jointColourE A r₀ p (fun r=>f (r i)*g (r j)) =
      pairColourE A (r₀ i) p f*pairColourE A (r₀ j) p g := by
  let w₁ : I→(Bool→V→Bool)→ℝ := fun a q=>if a=i then f q else 1
  let w₂ : I→(Bool→V→Bool)→ℝ := fun a q=>if a=j then g q else 1
  have select (k : I) (z : (Bool→V→Bool)→ℝ) (r : I→Bool→V→Bool) :
      (∏ a,if a=k then z (r a) else 1)=z (r k) := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro a _ h
      simp [h]
    · simp
  have hFn : (fun r : I→Bool→V→Bool=>f (r i)*g (r j))=
      (fun r=>∏ a,w₁ a (r a)*w₂ a (r a)) := by
    funext r
    rw [Finset.prod_mul_distrib]
    rw [show (∏ a,w₁ a (r a))=f (r i) from select i f r,
        show (∏ a,w₂ a (r a))=g (r j) from select j g r]
  rw [hFn,jointColour_expectation_product A r₀ p hA (fun a q=>w₁ a q*w₂ a q)]
  have hLocal (a : I) :
      pairColourE A (r₀ a) p (fun q=>w₁ a q*w₂ a q)=
        pairColourE A (r₀ a) p (w₁ a)*pairColourE A (r₀ a) p (w₂ a) := by
    by_cases hi : a=i
    · subst a
      simp [w₁,w₂,hij,pairColourE_one _ _ _ (h0 i)]
    · by_cases hj : a=j
      · subst a
        simp [w₁,w₂,hi,pairColourE_one _ _ _ (h0 j)]
      · simp [w₁,w₂,hi,hj,pairColourE_one _ _ _ (h0 a)]
  rw [Finset.prod_congr rfl (fun a _=>hLocal a),Finset.prod_mul_distrib]
  have hOne (k : I) (z : (Bool→V→Bool)→ℝ) :
      (∏ a,pairColourE A (r₀ a) p (fun q=>if a=k then z q else 1))=
        pairColourE A (r₀ k) p z := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro a _ ha
      simpa [ha] using pairColourE_one A (r₀ a) p (h0 a)
    · simp
  exact congrArg₂ (·*·) (hOne i f) (hOne j g)

end JSP960.BookPrivateCavity.SameM
