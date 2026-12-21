module

public import TrueFourCycleIndependentOffFreshNumericSignedRelativePrice
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Exact discrete accepted-grid telescope, for the two powers
needed after pairing the fresh signed drift with the gradient.
The proof uses the real decrement of the same density, not an
independent clock or a Riemann-sum approximation. -/
theorem off_fresh_grid_inverse_two_three
    (p : ℕ→ℝ) (J : ℕ) (Δ : ℝ) (hΔ : 0<Δ)
    (hP : ∀ i≤J,0<p i) (hStep : ∀ i<J,p (i+1)=p i-Δ) :
    (∑ i∈range J,1/(p i)^2) ≤ (1/p J-1/p 0)/Δ ∧
    (∑ i∈range J,1/(p i)^3) ≤ (1/(p J)^2-1/(p 0)^2)/(2*Δ) := by
  have hLocal (i : ℕ) (hi : i<J) :
      Δ/(p i)^2≤1/p (i+1)-1/p i ∧
      (2*Δ)/(p i)^3≤1/(p (i+1))^2-1/(p i)^2 := by
    let u := p i
    let v := p (i+1)
    have hu : 0<u := hP i hi.le
    have hv : 0<v := hP (i+1) (by omega)
    have huv : v≤u := by dsimp [u,v]; linarith only [hStep i hi,hΔ]
    have hEq : 1/v-1/u=Δ/(u*v) := by
      have h := hStep i hi
      change v=u-Δ at h
      rw [show Δ = u-v by linarith only [h]]
      field_simp [hu.ne',hv.ne']
      ring_nf
      simp
    have hL : Δ/u^2≤Δ/(u*v) :=
      div_le_div_of_nonneg_left hΔ.le (mul_pos hu hv) (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left huv hu.le)
    have hInv : 1/u≤1/v := div_le_div_of_nonneg_left (by norm_num) hv huv
    have hH : (2*Δ)/u^3≤(Δ/(u*v))*(1/v+1/u) := by
      calc
        _ = (Δ/u^2)*(1/u+1/u) := by field_simp [hu.ne']; ring
        _ ≤ _ := mul_le_mul hL (add_le_add_right hInv _) (by positivity) (by positivity)
    have hS : (Δ/(u*v))*(1/v+1/u)=1/v^2-1/u^2 := by
      rw [←hEq]
      field_simp [hu.ne',hv.ne']
      ring
    exact ⟨hEq.symm ▸ hL,hS ▸ hH⟩
  have hSum (f : ℕ→ℝ) (j : ℕ) : (∑ i∈range j,(f (i+1)-f i))=f j-f 0 := by
    induction j with
    | zero => simp
    | succ J ih => rw [Finset.sum_range_succ,ih]; ring
  constructor
  · apply (le_div_iff₀ hΔ).mpr
    rw [Finset.sum_mul]
    calc
      _ = ∑ i∈range J,Δ/(p i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i∈range J,(1/p (i+1)-1/p i) :=
        Finset.sum_le_sum (fun i hi=>(hLocal i (Finset.mem_range.mp hi)).1)
      _ = _ := hSum (fun i=>1/p i) J
  · apply (le_div_iff₀ (mul_pos (by norm_num) hΔ)).mpr
    rw [Finset.sum_mul]
    calc
      _ = ∑ i∈range J,(2*Δ)/(p i)^3 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i∈range J,(1/(p (i+1))^2-1/(p i)^2) :=
        Finset.sum_le_sum (fun i hi=>(hLocal i (Finset.mem_range.mp hi)).2)
      _ = _ := hSum (fun i=>1/(p i)^2) J

#print axioms off_fresh_grid_inverse_two_three
end
end JSP960.TrueFourCycle
