module

public import CriticalQueryCodegreeCentering
@[expose] public section

/-!
# Exact host operator and propagation of centered score norms
The one substantive spectral input is contraction of pA on the
Perron-orthogonal subspace. The graph itself supplies self-adjointness
and thus invariance of that subspace through arbitrarily many iterations.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [Fintype V]
noncomputable section

def hostStep (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (h : V → ℝ) (x : V) : ℝ :=
  p*(∑ z ∈ neighbors G x, h z)

def hostDot (a b : V → ℝ) : ℝ := ∑ z, a z*b z

def euclid (f : V → ℝ) : ℝ := √(∑ z, (f z)^2)

theorem hostStep_selfAdjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f g : V → ℝ) : hostDot (hostStep G p f) g = hostDot f (hostStep G p g) := by
  classical
  unfold hostDot hostStep neighbors hostHits
  have hL : ∑ z : V, p*(∑ x ∈ univ.filter (fun x => G.Adj z x), f x)*g z =
      ∑ z : V, ∑ x : V, if G.Adj z x then p*f x*g z else 0 := by
    apply sum_congr rfl
    intro z _
    simp only [sum_filter,mul_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h : G.Adj z x <;> simp [h]
  have hR : ∑ z : V, f z*(p*(∑ x ∈ univ.filter (fun x => G.Adj z x), g x)) =
      ∑ z : V, ∑ x : V, if G.Adj x z then p*f z*g x else 0 := by
    apply sum_congr rfl
    intro z _
    simp only [sum_filter,mul_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases ha : G.Adj z x
    · simp only [ha,ha.symm,if_true]
      ring
    · have hb : ¬G.Adj x z := fun h => ha h.symm
      simp [ha,hb]
  rw [hL,hR,sum_comm]

theorem hostStep_sup (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (hp : 0 ≤ p)
    (f : V → ℝ) (b Δ : ℝ) (hb : 0 ≤ b) (hf : ∀ z, |f z| ≤ b)
    (hdeg : ∀ z, degreeReal G z ≤ Δ) (x : V) :
    |hostStep G p f x| ≤ p*Δ*b := by
  unfold hostStep
  rw [abs_mul,abs_of_nonneg hp]
  have h := sum_le_sum (s := neighbors G x) (fun z _ => hf z)
  simp only [sum_const,nsmul_eq_mul] at h
  have hd : ((neighbors G x).card : ℝ) ≤ Δ := hdeg x
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (h.trans (mul_le_mul_of_nonneg_right hd hb))) hp).trans_eq (by ring)

theorem centered_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (p ξ : ℝ)
    (φ f : V → ℝ) (hφ : ∀ x, hostStep G p φ x = ξ*φ x) (hc : hostDot f φ = 0) :
    hostDot (hostStep G p f) φ = 0 := by
  rw [hostStep_selfAdjoint]
  have h : hostDot f (hostStep G p φ) = ξ*hostDot f φ := by
    unfold hostDot
    simp only [hφ,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [h,hc,mul_zero]

theorem eval_le_euclid (f : V → ℝ) (x : V) : |f x| ≤ euclid f := by
  unfold euclid
  have h : (f x)^2 ≤ ∑ z, (f z)^2 :=
    single_le_sum (s := univ) (fun z _ => sq_nonneg (f z)) (mem_univ x)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem euclid_le_sqrt_card (f : V → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ x, |f x| ≤ b) : euclid f ≤ √(Fintype.card V : ℝ)*b := by
  unfold euclid
  have h (z : V) : (f z)^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f z)) (hf z) 2
  have hh := sum_le_sum (s := (univ : Finset V)) (fun z _ => h z)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb])

/-- Once the actual host has a good non-Perron contraction, each successive
test is truly more mixed. A centered host-label statistic cannot incur
a lost factor B in the coefficient calibration. -/
theorem centered_iterates_uniform (G : SimpleGraph V) [DecidableRel G.Adj] (p ξ ω : ℝ)
    (φ f : V → ℝ) (hω : 0 ≤ ω)
    (hφ : ∀ x, hostStep G p φ x = ξ*φ x) (hc : hostDot f φ = 0)
    (hcontract : ∀ h, hostDot h φ = 0 → euclid (hostStep G p h) ≤ ω*euclid h)
    (s : ℕ) (x : V) :
    |(hostStep G p)^[s] f x| ≤ ω^s*euclid f := by
  have hz (j : ℕ) : hostDot ((hostStep G p)^[j] f) φ = 0 := by
    induction j with
    | zero => exact hc
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact centered_invariant G p ξ φ _ hφ ih
  have hb (j : ℕ) : euclid ((hostStep G p)^[j] f) ≤ ω^j*euclid f := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ((hcontract _ (hz j)).trans (mul_le_mul_of_nonneg_left ih hω)).trans_eq
        (by rw [pow_succ]; ring)
  exact (eval_le_euclid _ _).trans (hb s)

#print axioms hostStep_selfAdjoint
#print axioms centered_iterates_uniform
end
end JSP960.CriticalQuery.FixedSample

