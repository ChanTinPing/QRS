module

public import TrueFourCycleLongInjectiveEndpointWord
public import TrueFourCycleLongInjectiveSeamWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- Injective endpoint charts preserve genuine multiplicity. Positivity
is needed only when completing the constrained image to all words. -/
theorem longInjective_weighted_endpoint_projection
    (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y) (m : ℕ) (x z : I)
    (q : X ↪ (Fin m→I)) (c : X→ℝ)
    (hC : ∀ i,c i ≤ longInjectiveEndpointWord K m x z (q i)) :
    (∑ i,c i) ≤ (K^(m+1)) x z := by
  classical
  calc
    _ ≤ ∑ i,longInjectiveEndpointWord K m x z (q i) := sum_le_sum (fun i _=>hC i)
    _ = ∑ u∈Finset.univ.map q,longInjectiveEndpointWord K m x z u := by rw [Finset.sum_map]
    _ ≤ _ := longInjective_endpoint_word_support K hK m x z _

omit [Fintype I] [DecidableEq I] in
theorem longInjective_endpoint_positive_constant
    (K : Matrix I I ℝ) (m : ℕ) (x z : I) (u : Fin m→I) (c : ℝ)
    (hStep : ∀ i : Fin (m+1),
      K ((Fin.cons (α:=fun _ : Fin (m+1)=>I) x u) i) ((Fin.snoc (α:=fun _ : Fin (m+1)=>I) u z) i)=c) :
    longInjectiveEndpointWord K m x z u = c^(m+1) := by
  induction m generalizing x with
  | zero =>
    have h := hStep 0
    simpa [longInjectiveEndpointWord] using h
  | succ m hm =>
    have hSnoc : Fin.snoc (α:=fun _ : Fin (m+1+1)=>I) u z=Fin.cons (α:=fun _ : Fin (m+1+1)=>I) (u 0) (Fin.snoc (α:=fun _ : Fin (m+1)=>I) (Fin.tail u) z) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    have h₀ : K x (u 0)=c := by
      have h := hStep 0
      simp only [hSnoc, Fin.cons_zero] at h
      exact h
    have ht : ∀ i : Fin (m+1),
        K ((Fin.cons (α:=fun _ : Fin (m+1)=>I) (u 0) (Fin.tail u)) i) ((Fin.snoc (α:=fun _ : Fin (m+1)=>I) (Fin.tail u) z) i)=c := by
      intro i
      have h := hStep i.succ
      simp only [hSnoc, Fin.cons_succ, Fin.cons_self_tail] at h
      simpa only [Fin.cons_self_tail] using h
    change K x (u 0) * longInjectiveEndpointWord K m (u 0) z (Fin.tail u)=_
    rw [h₀,hm _ _ ht,pow_succ' c (m+1)]

end
end JSP960.TrueFourCycle
