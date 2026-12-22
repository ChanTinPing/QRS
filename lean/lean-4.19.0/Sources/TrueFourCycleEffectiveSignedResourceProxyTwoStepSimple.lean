module

public import TrueFourCycleEffectiveSignedResourceProxyTwoStepSaving
public import TrueFourCycleEffectiveUnrestrictedWalkConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem effective_proxy_prefix_word_power (A : Matrix V V ℝ) (k : ℕ) (u v : V) :
    (∑ x : Fin k→V, if effectiveWalkTarget u x=v then
      ∏ j : Fin k, effectiveWalkStep (fun _=>A) u x j 0 else 0)=(A^k) u v := by
  induction k generalizing u with
  | zero => simp [effectiveWalkTarget,Matrix.one_apply]
  | succ k ih =>
    let G (x : Fin (k+1)→V) := if effectiveWalkTarget u x=v then
      ∏ j : Fin (k+1), effectiveWalkStep (fun _=>A) u x j 0 else 0
    change (∑ x,G x)=_
    calc
      _ = ∑ z : V,∑ xs : Fin k→V,G (Fin.cons z xs) := by
        calc
          _ = ∑ p : V×(Fin k→V),G ((Fin.consEquiv (fun _ : Fin (k+1)=>V)) p) :=
            ((Fin.consEquiv (fun _ : Fin (k+1)=>V)).sum_comp G).symm
          _ = _ := Fintype.sum_prod_type _
      _ = ∑ z,A u z*(A^k) z v := by
        apply sum_congr rfl
        intro z _
        rw [←ih z,mul_sum]
        apply sum_congr rfl
        intro x _
        unfold G
        rw [effective_target_cons,Fin.prod_univ_succ,effective_walk_step_cons_zero]
        simp_rw [effective_walk_step_cons_succ]
        split_ifs <;> simp
      _ = _ := by rw [pow_succ',Matrix.mul_apply]

/-- Arbitrary stricter simple-roster predicate on the labelled path.
The only requirement for the bound is that its penultimate-before-last
vertex differs from the terminal vertex. All other exclusions pad out. -/
theorem effective_proxy_two_step_on_simple_roster (A : Matrix V V ℝ) (k : ℕ)
    (u v : V) (ok : (Fin k→V)→V→Prop)
    {D K : ℝ} (hD : 0≤D) (hK : 0≤K) (hA : ∀ i j,0≤A i j) (hc : ∀ i,(∑ j,A i j)≤D)
    (h₂ : ∀ i j,i≠j→(A*A) i j≤K)
    (hOk : ∀ x y,ok x y→effectiveWalkTarget u x≠v) :
    (∑ p : (Fin k→V)×V,if ok p.1 p.2 then
      (∏ j : Fin k,effectiveWalkStep (fun _=>A) u p.1 j 0)*A (effectiveWalkTarget u p.1) p.2*A p.2 v
      else 0)≤D^k*K := by
  let W := fun (x : Fin k→V)=>∏ j : Fin k,effectiveWalkStep (fun _=>A) u x j 0
  have hW (x : Fin k→V) : 0≤W x := Finset.prod_nonneg fun j _=>hA _ _
  have H (x : Fin k→V) (y : V) :
      (if ok x y then W x*A (effectiveWalkTarget u x) y*A y v else 0)≤
      if effectiveWalkTarget u x≠v then W x*A (effectiveWalkTarget u x) y*A y v else 0 := by
    by_cases hh : ok x y
    · simp [hh,hOk x y hh]
    · by_cases hs : effectiveWalkTarget u x=v
      · simp [hh,hs]
      · simp [hh,hs,mul_nonneg (mul_nonneg (hW x) (hA _ _)) (hA _ _)]
  calc
    _ ≤ ∑ p : (Fin k→V)×V,if effectiveWalkTarget u p.1≠v then
        W p.1*A (effectiveWalkTarget u p.1) p.2*A p.2 v else 0 :=
      sum_le_sum fun p _=>H p.1 p.2
    _ = ∑ x : Fin k→V,if effectiveWalkTarget u x≠v then W x*(A*A) (effectiveWalkTarget u x) v else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      by_cases h : effectiveWalkTarget u x=v
      · simp [h]
      · simp only [ite_eq_left h,Matrix.mul_apply,mul_sum,mul_assoc]
    _ = ∑ i,if i≠v then (A^k) u i*(A*A) i v else 0 := by
      have H (i : V) :
          (if i≠v then (A^k) u i*(A*A) i v else 0) =
            ∑ x : Fin k→V, if effectiveWalkTarget u x=i then
              (if i≠v then W x*(A*A) i v else 0) else 0 := by
        by_cases h : i=v
        · simp [h]
        · simp only [ite_eq_left h,←effective_proxy_prefix_word_power A k u i,sum_mul,ite_mul,zero_mul,W]
      simp_rw [H]
      rw [sum_comm]
      symm
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (effectiveWalkTarget u x)]
      · simp
      · intro i _ h
        simp [Ne.symm h]
      · simp
    _ ≤ _ := effective_proxy_two_step_power_bound A hD hK hA hc h₂ u v k

#print axioms effective_proxy_two_step_on_simple_roster
end
end JSP960.TrueFourCycle
