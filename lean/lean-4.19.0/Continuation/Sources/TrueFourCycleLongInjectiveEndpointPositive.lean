module

public import TrueFourCycleLongInjectiveEndpointWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
theorem longInjective_endpoint_word_pos_iff {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y) (m : ℕ) (x z : I) (u : Fin m→I) :
    0<longInjectiveEndpointWord K m x z u ↔
      ∀ i : Fin (m+1),0<K (Fin.cons (α:=fun _=>I) x u i) (Fin.snoc (α:=fun _=>I) u z i) := by
  induction m generalizing x with
  | zero =>
    constructor
    · intro H i
      have hi : i=0 := by omega
      subst i
      exact H
    · intro H
      exact H 0
  | succ m hm =>
    let T := Fin.tail u
    have hSnoc : Fin.snoc (α:=fun _=>I) u z=Fin.cons (α:=fun _=>I) (u 0) (Fin.snoc (α:=fun _=>I) T z) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    have hRest : ∀ i : Fin (m+1),
        K (Fin.cons (α:=fun _=>I) x u i.succ) (Fin.snoc (α:=fun _=>I) u z i.succ) =
        K (Fin.cons (α:=fun _=>I) (u 0) T i) (Fin.snoc (α:=fun _=>I) T z i) := by
      intro i
      simp only [hSnoc,Fin.cons_succ,T,Fin.cons_self_tail]
    have hHead : K (Fin.cons (α:=fun _=>I) x u 0) (Fin.snoc (α:=fun _=>I) u z 0)=K x (u 0) := by
      simp only [hSnoc,Fin.cons_zero]
    constructor
    · intro H i
      change 0<K x (u 0)*longInjectiveEndpointWord K m (u 0) z T at H
      have h₀ : 0<K x (u 0) := by
        apply lt_of_not_ge
        intro h
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h
          (longInjective_endpoint_word_nonneg K hK m _ _ _))) H
      have h₁ : 0<longInjectiveEndpointWord K m (u 0) z T := by
        apply lt_of_not_ge
        intro h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hK _ _) h)) H
      refine Fin.cases ?_ (fun j=>?_) i
      · rwa [hHead]
      · rw [hRest]
        exact (hm _ T).mp h₁ j
    · intro H
      have h₀ := H 0
      rw [hHead] at h₀
      have h₁ := (hm (u 0) T).mpr (fun j=>by simpa only [hRest] using H j.succ)
      exact mul_pos h₀ h₁

end
end JSP960.TrueFourCycle
