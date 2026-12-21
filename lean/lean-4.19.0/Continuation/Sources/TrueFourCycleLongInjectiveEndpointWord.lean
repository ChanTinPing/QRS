module

public import Mathlib.Data.Fin.Tuple.Basic
public import TrueFourCycleLongInjectiveLinkPin
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exactly m intermediate labels, with the destination fixed. The
two endpoint positions are never summed over. -/
def longInjectiveEndpointWord (K : Matrix I I ℝ) : (m : ℕ) → I → I → (Fin m → I) → ℝ
  | 0, x, z, _ => K x z
  | m+1, x, z, u => K x (u 0) * longInjectiveEndpointWord K m (u 0) z (Fin.tail u)

theorem longInjective_endpoint_word_sum (K : Matrix I I ℝ) (m : ℕ) (x z : I) :
    (∑ u : Fin m → I, longInjectiveEndpointWord K m x z u) = (K^(m+1)) x z := by
  induction m generalizing x with
  | zero =>
    have hF : (Finset.univ : Finset (Fin 0 → I)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun u _=>funext fun a=>a.elim0⟩
    rw [hF,Finset.sum_singleton]
    simp [longInjectiveEndpointWord]
  | succ m hm =>
    let e : (Fin (m+1) → I) ≃ I × (Fin m → I) :=
      { toFun := fun u=>(u 0,Fin.tail u)
        invFun := fun a=>Fin.cons a.1 a.2
        left_inv := by intro u; ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [Fin.tail]
        right_inv := by intro a; simp }
    calc
      _ = ∑ u : I × (Fin m → I), K x u.1 * longInjectiveEndpointWord K m u.1 z u.2 :=
        Fintype.sum_equiv e _ _ (fun _=>rfl)
      _ = ∑ y : I, K x y * (K^(m+1)) y z := by
        rw [Fintype.sum_prod_type]
        simp only [←Finset.mul_sum,hm]
      _ = (K^(m+2)) x z := by rw [pow_succ' K (m+1),Matrix.mul_apply]

theorem longInjective_endpoint_word_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y)
    (m : ℕ) (x z : I) (u : Fin m→I) : 0≤longInjectiveEndpointWord K m x z u := by
  induction m generalizing x with
  | zero => exact hK x z
  | succ m hm => exact mul_nonneg (hK x (u 0)) (hm _ _)

theorem longInjective_endpoint_word_support (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y)
    (m : ℕ) (x z : I) (S : Finset (Fin m→I)) :
    (∑ u∈S,longInjectiveEndpointWord K m x z u)≤(K^(m+1)) x z := by
  rw [←longInjective_endpoint_word_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _=>
    longInjective_endpoint_word_nonneg K hK m x z u

end
end JSP960.TrueFourCycle
