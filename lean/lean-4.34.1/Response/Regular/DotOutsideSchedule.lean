module

public import Response.Regular.DotOutsideCoinTail
public import Response.Regular.DotOutsideTape
public import Response.Regular.DotOutsideNormalized
@[expose] public section

/-! Explicit control of the whole finite query schedule. It is an exact
finite inequality in the actual permutation model, not an input about an
asymptotic graph law. -/

open Filter Finset Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

theorem priced_pointwise {n : ℕ} {b c R t : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (A B : ℕ → ℝ)
    (h : ∀ i < n+1, A i ≤ c*B i + if R ≤ 2*(i:ℝ)-n then 1 else 0) :
    pricedBinomial n b A ≤ c*pricedBinomial n b B + exp ((n:ℝ)*t^2/2 - t*R) := by
  rw [pricedBinomial_exact,pricedBinomial_exact]
  let w := fun i => binWeight (1/2) n i * b^(n-i)
  have bw (i : ℕ) : 0 ≤ binWeight (1/2) n i := by unfold binWeight; positivity
  have wnn (i : ℕ) : 0 ≤ w i := mul_nonneg (bw i) (pow_nonneg hb.1 _)
  have wmass (i : ℕ) : w i ≤ binWeight (1/2) n i :=
    mul_le_of_le_one_right (bw i) (pow_le_one₀ hb.1 hb.2)
  calc
    _ ≤ ∑ i ∈ range (n+1), w i * (c*B i + if R ≤ 2*(i:ℝ)-n then 1 else 0) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (wnn i)
    _ = c*(∑ i ∈ range (n+1),w i*B i) +
          ∑ i ∈ (range (n+1)).filter (fun i : ℕ => R ≤ 2*(i:ℝ)-n), w i := by
      simp_rw [mul_add, sum_add_distrib]
      rw [mul_sum, sum_filter]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · exact sum_congr rfl fun i _ => by split <;> simp_all
    _ ≤ _ := add_le_add le_rfl
      ((sum_le_sum fun i _ => wmass i).trans (fair_tail n R t ht))

variable {N k : ℕ}

def mixPay (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k) (m T j : ℕ) : ℝ :=
  pricedBinomial j ((Response.ER.q k a.val a.val)^(alpha m))
    (fun e => probabilityPay hk a E m e (T-j))

theorem mixPay_step (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (E : Ensemble (Fin N) k) {m T r j : ℕ} (hj : j < T) (hr : 2 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) :
    mixPay hk a E m T (j+1) ≤
      (1 + 1 / (2*a.val^(alpha m)*((r:ℝ)-1))) * mixPay hk a E m T j +
      exp ((j:ℝ)*t^2/2-t*((N:ℝ)-r-T+1)) := by
  let b : ℝ := (Response.ER.q k a.val a.val)^(alpha m)
  let h := T-(j+1)
  let c := 1+1/(2*a.val^(alpha m)*((r:ℝ)-1))
  have nh : T-j = h+1 := by unfold h; omega
  have hb : b ∈ Set.Icc (0:ℝ) 1 := by
    have nn := (q_pos hk a a).le
    refine ⟨rpow_nonneg nn _, rpow_le_one nn ?_ (alpha_pos _).le⟩
    unfold Response.ER.q
    exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr a.property.2)
      (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _))
  have hc : 1 ≤ c := by
    have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
    unfold c
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith)))
  unfold mixPay
  rw [pricedBinomial_succ,nh]
  apply priced_pointwise hb ht
  intro e _
  change (probabilityPay hk a E m (e+1) h+b*probabilityPay hk a E m e h)/2 ≤
    c*probabilityPay hk a E m e (h+1) + if (N:ℝ)-r-T+1 ≤ 2*(e:ℝ)-j then 1 else 0
  by_cases good : 2*e+h+r ≤ N
  · have fits : 2*e+h+2 ≤ N := by omega
    have cg : 1 + 1/(2*a.val^(alpha m)*(((N-(2*e+h):ℕ):ℝ)-1)) ≤ c := by
      have cap : r ≤ N-(2*e+h) := by omega
      have capR : (r:ℝ) ≤ ((N-(2*e+h):ℕ):ℝ) := by exact_mod_cast cap
      have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
      have pos : 0 < 2*a.val^(alpha m)*((r:ℝ)-1) :=
        mul_pos (by positivity) (by linarith)
      unfold c
      apply add_le_add le_rfl
      exact one_div_le_one_div_of_le pos
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine (normalized_hybrid_step hk a ha E fits).trans
      ((mul_le_mul_of_nonneg_right cg (probabilityPay_unit hk a E m e (h+1)).1).trans ?_)
    split <;> linarith
  · have hhR : (h:ℝ) + (j:ℝ)+1 = T := by exact_mod_cast (show h+j+1=T by omega)
    have bb : (N:ℝ) < 2*(e:ℝ)+(h:ℝ)+(r:ℝ) := by
      exact_mod_cast (show N < 2*e+h+r by omega)
    rw [ite_eq_left (show (N:ℝ)-r-T+1 ≤ 2*(e:ℝ)-j by linarith)]
    have e1 := (probabilityPay_unit hk a E m (e+1) h).2
    have e0 := mul_le_of_le_one_right (probabilityPay_unit hk a E m e h).1 hb.2
    have e0' := (probabilityPay_unit hk a E m e h).2
    have H : 0 ≤ c*probabilityPay hk a E m e (h+1) :=
      mul_nonneg (by linarith) (probabilityPay_unit hk a E m e (h+1)).1
    have e0'' : b*probabilityPay hk a E m e h ≤ 1 := by
      rw [mul_comm]
      exact e0.trans e0'
    linarith

theorem mixPay_schedule_bound (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (E : Ensemble (Fin N) k) (m T r : ℕ) (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    mixPay hk a E m T T ≤
      (1 + 1 / (2*a.val^(alpha m)*((r:ℝ)-1)))^T *
       (mixPay hk a E m T 0 + (T:ℝ)*exp ((T:ℝ)*t^2/2-t*((N:ℝ)-r-T+1))) := by
  have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hc : 1 ≤ 1 + 1 / (2*a.val^(alpha m)*((r:ℝ)-1)) :=
    le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith)))
  apply hybrid_accumulate _ hc (exp_pos _).le
  intro j hj
  refine (mixPay_step hk a ha E hj hr ht).trans (add_le_add le_rfl ?_)
  apply exp_le_exp.mpr
  have jT : (j:ℝ) ≤ T := by exact_mod_cast (Nat.le_of_lt hj)
  nlinarith [mul_le_mul_of_nonneg_right jT (sq_nonneg t)]

#print axioms mixPay_schedule_bound
end Response.Regular.DotOuter
