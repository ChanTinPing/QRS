module

public import BookPrivateCavitySameMReservoirGaussianPointwise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

noncomputable def logActivityMoment (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 : ℂ) (d : ℕ) (w : ℂ) : ℂ :=
  ∑ I∈L.powerset,if Compatible A C I then (I.card:ℂ)^d*(a0*Complex.exp w)^I.card else 0

theorem logActivityMoment_derivative (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a0 : ℂ) (d : ℕ) (w : ℂ) :
    HasDerivAt (logActivityMoment L A C a0 d) (logActivityMoment L A C a0 (d+1) w) w := by
  unfold logActivityMoment
  apply HasDerivAt.fun_sum
  intro I _
  by_cases h : Compatible A C I
  · simp only [ite_eq_left h]
    have hf := (((Complex.hasDerivAt_exp w).const_mul a0).pow I.card).const_mul ((I.card:ℂ)^d)
    have hpow : (I.card:ℂ)*(a0*Complex.exp w)^(I.card-1)*(a0*Complex.exp w) =
        (I.card:ℂ)*(a0*Complex.exp w)^I.card := by
      by_cases h0 : I.card=0
      · simp [h0]
      · have hc : I.card-1+1=I.card := by omega
        rw [mul_assoc,←pow_succ,hc]
    rw [hpow] at hf
    simpa [pow_succ,mul_assoc] using hf
  · simp only [ite_eq_right h]
    exact hasDerivAt_const w 0

theorem logActivityMoment_zero (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 : ℂ) :
    logActivityMoment L A C a0 0=logActivityPartition L A C a0 := by
  funext w
  simp [logActivityMoment,logActivityPartition,partition,Finset.prod_const]

theorem logActivity_deriv_eq_moment (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 : ℂ) :
    deriv (logActivityPartition L A C a0)=logActivityMoment L A C a0 1 := by
  funext w
  rw [←logActivityMoment_zero L A C a0]
  exact (logActivityMoment_derivative L A C a0 0 w).deriv

noncomputable def ordinaryRealMoment (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (d : ℕ) : ℝ :=
  ∑ I∈L.powerset, if Compatible A C I then (I.card:ℝ)^d*a^I.card else 0

theorem logActivityMoment_real_zero (L : Finset E) (A : Finset K) (C : K→Finset E) (a : ℝ) (d : ℕ) :
    logActivityMoment L A C (a:ℂ) d 0=(ordinaryRealMoment L A C a d:ℂ) := by
  unfold logActivityMoment ordinaryRealMoment
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hC : Compatible A C I <;> simp [hC]

theorem ordinaryRealMoment_zero_pos (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (hA : Admissible Δ L A C) (a : ℝ) (ha : 0≤a) :
    1≤ordinaryRealMoment L A C a 0 := by
  unfold ordinaryRealMoment
  have hFeas : Compatible A C ∅ := by
    intro k hk h
    obtain ⟨x,hx⟩ := (hA.1 k hk).1
    exact Finset.notMem_empty x (h hx)
  have h := Finset.single_le_sum (s:=L.powerset)
    (f:=fun I => if Compatible A C I then (I.card:ℝ)^0*a^I.card else 0)
    (fun I _ => by
      change 0≤(if Compatible A C I then (I.card:ℝ)^0*a^I.card else 0)
      split <;> positivity) (Finset.mem_powerset.mpr (Finset.empty_subset _))
  simpa [hFeas] using h

noncomputable def ordinaryMean (L : Finset E) (A : Finset K) (C : K→Finset E) (a : ℝ) :=
  ordinaryRealMoment L A C a 1/ordinaryRealMoment L A C a 0

noncomputable def ordinaryVariance (L : Finset E) (A : Finset K) (C : K→Finset E) (a : ℝ) :=
  ordinaryRealMoment L A C a 2/ordinaryRealMoment L A C a 0-(ordinaryMean L A C a)^2

theorem reservoir_cumulants_mean_variance (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (hA : Admissible Δ L A C) (a : ℝ) (ha : 0≤a) :
    logDerivative (logActivityPartition L A C (a:ℂ)) 0=(ordinaryMean L A C a:ℂ) ∧
      deriv (logDerivative (logActivityPartition L A C (a:ℂ))) 0=(ordinaryVariance L A C a:ℂ) := by
  let Z := logActivityPartition L A C (a:ℂ)
  let H := logActivityMoment L A C (a:ℂ)
  have h0 : H 0=Z := logActivityMoment_zero L A C (a:ℂ)
  have h1 : deriv Z=H 1 := logActivity_deriv_eq_moment L A C (a:ℂ)
  have hn : Z 0≠0 := by
    rw [←h0]
    have he : H 0 0=(ordinaryRealMoment L A C a 0:ℂ) := logActivityMoment_real_zero L A C a 0
    rw [he]
    exact_mod_cast (show ordinaryRealMoment L A C a 0≠0 from ne_of_gt
      (lt_of_lt_of_le zero_lt_one (ordinaryRealMoment_zero_pos L A C Δ hA a ha)))
  have hG : logDerivative Z = fun w => H 1 w/H 0 w := by
    funext w
    unfold logDerivative
    rw [h0,h1]
  change logDerivative Z 0=(ordinaryMean L A C a:ℂ) ∧
      deriv (logDerivative Z) 0=(ordinaryVariance L A C a:ℂ)
  rw [hG]
  have hcast (d : ℕ) : H d 0=(ordinaryRealMoment L A C a d:ℂ) := logActivityMoment_real_zero L A C a d
  constructor
  · simp [hcast,ordinaryMean]
  · have hD₁ : HasDerivAt (H 1) (H 2 0) 0 := logActivityMoment_derivative L A C (a:ℂ) 1 0
    have hD₀ : HasDerivAt (H 0) (H 1 0) 0 := logActivityMoment_derivative L A C (a:ℂ) 0 0
    have hDer := hD₁.fun_div hD₀ (show H 0 0≠0 by simpa [h0] using hn)
    rw [hDer.deriv,hcast,hcast,hcast]
    unfold ordinaryVariance ordinaryMean
    push_cast
    have hR : (ordinaryRealMoment L A C a 0:ℂ)≠0 := by rwa [←hcast,h0]
    field_simp [hR]

end JSP960.BookPrivateCavity.SameM.Reservoir
