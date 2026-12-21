module

public import CriticalQueryReferenceLateEmptyDrift
public import CriticalQuerySignedBatchMGF
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]

def referenceBirthCount (w : E→Bool) : ℝ := ∑ e, if w e then (1:ℝ) else 0

omit [Fintype Ω] in
theorem reference_birth_mgf_formula (q : ℝ) (hp : 0≤q) (hq : q≤1) (θ : ℝ) :
    pathMean (bitField (E:=E) q hp hq)
      (fun w => Real.exp (θ*(referenceBirthCount w-q*(Fintype.card E:ℝ)))) =
      Real.exp (-(θ*q*(Fintype.card E:ℝ))) *
        (1-q+q*Real.exp θ)^Fintype.card E := by
  classical
  unfold pathMean
  have he (w : E→Bool) : Real.exp (θ*(referenceBirthCount w-q*(Fintype.card E:ℝ))) =
      Real.exp (-(θ*q*(Fintype.card E:ℝ))) * ∏ e,Real.exp (θ*(if w e then (1:ℝ) else 0)) := by
    rw [←Real.exp_sum,←Real.exp_add,←mul_sum,referenceBirthCount]
    congr 1
    ring
  simp_rw [he]
  simp only [bitField]
  have hRe (w : E→Bool) :
      (∏ e,bernWeight q (w e)) *
        (Real.exp (-(θ*q*(Fintype.card E:ℝ))) *
          ∏ e,Real.exp (θ*(if w e then (1:ℝ) else 0))) =
      Real.exp (-(θ*q*(Fintype.card E:ℝ))) *
        ∏ e,bernWeight q (w e)*Real.exp (θ*(if w e then (1:ℝ) else 0)) := by
    rw [prod_mul_distrib]
    ring
  simp_rw [hRe,←mul_sum]
  congr 1
  rw [←Fintype.piFinset_univ, sum_prod_piFinset univ (fun (_ : E) (b : Bool) => bernWeight q b * Real.exp (θ * (if b then 1 else 0)))]
  simp [Fintype.sum_bool,bernWeight,add_comm]

omit [Fintype Ω] in
theorem reference_birth_mgf (q : ℝ) (hp : 0≤q) (hq : q≤1) (θ : ℝ) (hθ : |θ|≤1) :
    pathMean (bitField (E:=E) q hp hq)
      (fun w => Real.exp (θ*(referenceBirthCount w-q*(Fintype.card E:ℝ)))) ≤
      Real.exp (θ^2*q*(Fintype.card E:ℝ)) := by
  rw [reference_birth_mgf_formula]
  have he : Real.exp θ-1-θ ≤ θ^2 := (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using Real.abs_exp_sub_one_sub_id_le hθ)
  have hNon : 0≤1-q+q*Real.exp θ := add_nonneg (sub_nonneg.mpr hq) (by positivity)
  have hOne : 1-q+q*Real.exp θ ≤ Real.exp (q*(Real.exp θ-1)) := by
    have H := Real.add_one_le_exp (q*(Real.exp θ-1))
    linarith
  calc
    _ ≤ Real.exp (-(θ*q*(Fintype.card E:ℝ))) *
        Real.exp (q*(Real.exp θ-1))^Fintype.card E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNon hOne _) (by positivity)
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp)
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]

omit [Fintype E] [DecidableEq E] in
/-- The late non-hit probability after the interval MGF has been paid.
The finite factor is K possible excursion starts, not a conditional
estimate on the random start itself. -/
theorem reference_late_no_empty_probability (p : FiniteLaw Ω)
    (Q B : Ω→ℕ→ℕ) (μ : Ω→ℕ→ℝ) (K : ℕ) (q δ θ A : ℝ)
    (hq : 0≤q) (hδ : 0≤δ) (hθ : 0≤θ)
    (h0 : ∀ x,Q x 0=0)
    (hstep : ∀ x i, i<2*K →(Q x (i+1):ℝ)=(Q x i:ℝ)+(B x i:ℝ)-1+(if Q x i=0 then 1 else 0))
    (hMean : ∀ x i, i<2*K → μ x i≤1+δ-q*(i:ℝ))
    (hMGF : ∀ j<K,pathMean p
      (fun x => Real.exp (θ*(∑ i∈Ico j (2*K),((B x i:ℝ)-μ x i)))) ≤ Real.exp A) :
    eventProb p (fun x => ∀ i,K ≤ i → i ≤ 2*K → Q x i≠0) ≤
      (K:ℝ)*Real.exp (A-θ*(q*(K:ℝ)^2-2*(K:ℝ)*δ)) := by
  classical
  let s := q*(K:ℝ)^2-2*(K:ℝ)*δ
  let ev (j : ℕ) (x : Ω) := s≤∑ i∈Ico j (2*K),((B x i:ℝ)-μ x i)
  have hC (j : ℕ) (hj : j<K) : eventProb p (ev j)≤Real.exp (A-θ*s) := by
    simpa only [eventProb,eventMass,sum_filter] using
      eventMass_chernoff p (fun x => ∑ i∈Ico j (2*K),((B x i:ℝ)-μ x i)) θ s A hθ (hMGF j hj)
  calc
    _ ≤ eventProb p (fun x => ∃ j∈range K, ev j x) :=
      eventProb_mono _ _ _ (fun x h => by
        obtain ⟨j,hj,he⟩ := reference_late_empty_forces_centered_deviation
          (Q x) (B x) (μ x) K q δ hq hδ (h0 x) (hstep x) (hMean x) h
        exact ⟨j,mem_range.mpr hj,he⟩)
    _ ≤ ∑ j∈range K,eventProb p (ev j) := eventProb_union_le p (range K) ev
    _ ≤ ∑ _j∈range K, Real.exp (A-θ*s) :=
      sum_le_sum (fun j hj => hC j (mem_range.mp hj))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

end
end JSP960.CriticalQuery.Reference
