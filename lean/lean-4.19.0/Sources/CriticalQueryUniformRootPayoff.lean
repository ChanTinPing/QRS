module

public import CriticalQueryMixedGenealogySum
public import CriticalQueryRootOnlyDomination
@[expose] public section

/-!
# Uniform-root payoff in the actual host's bounded-depth private forest
For nonnegative terminal payoffs the averaged spectral statement costs
only the true population mean. In particular the second-moment degree
correction is transferred to the adaptively processed set through the same
root-only density bridge used for rare marked triples.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V]

theorem hostStep_perron_projection (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (φ f : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x) (s : ℕ) :
    hostDot ((hostStep G p)^[s] f) φ=ν^s*hostDot f φ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply',hostStep_selfAdjoint]
    have he (g : V→ℝ) : hostDot g (hostStep G p φ)=ν*hostDot g φ := by
      unfold hostDot
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [hφ]; ring
    rw [he,ih,pow_succ]
    ring

theorem walkEval_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) (hp : 0≤p) (s : ℕ) (x : V) (f : V→ℝ) (hf : ∀ z,0≤f z) :
    0≤walkEval G p s x f := by
  exact sum_nonneg (fun w _ => mul_nonneg (walkWeight_nonneg G p hp s x w) (hf _))

/-- Starting uniformly in the actual host, an arbitrary finite collection
of large local payoffs is not amplified by having chosen the walk labels
adaptively. No upper bound on the payoff's maximum is used. -/
theorem average_private_walk_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (hp : 0≤p) (hν : 0≤ν) (φ f : V→ℝ)
    (hφ : ∀ x, hostStep G p φ x=ν*φ x) (h0 : ∀ x,1/2≤φ x) (h2 : ∀ x,φ x≤2)
    (hf : ∀ x,0≤f x) (s : ℕ) :
    (∑ x, walkEval G p s x f)/(Fintype.card V:ℝ) ≤
      4*ν^s*((∑ x,f x)/(Fintype.card V:ℝ)) := by
  have hE : (∑ x, walkEval G p s x f*φ x) = ν^s*(∑ x, f x*φ x) := by
    unfold walkEval
    simp_rw [walk_payoff_eq_iterate]
    exact hostStep_perron_projection G p ν φ f hφ s
  have he (x : V) : walkEval G p s x f ≤ 2*(walkEval G p s x f*φ x) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (1:ℝ)≤2*φ x by linarith[h0 x]) (walkEval_nonneg G p hp s x f hf)
    nlinarith
  have he' := sum_le_sum (s := (univ : Finset V)) (fun x _ => he x)
  rw [← mul_sum,hE] at he'
  have hB : ∑ x, f x*φ x≤(∑ x,f x)*2 := by
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (hf x)
  have hC := mul_le_mul_of_nonneg_left hB (show 0≤2*ν^s by positivity)
  have hsum : ∑ x, walkEval G p s x f≤(4*ν^s)*(∑ x,f x) := by linarith
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

theorem bounded_depth_average_private (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν C H R : ℝ) (hp : 0≤p) (hν : 0≤ν) (hR : 0<R) (hC : 0≤C)
    (hνU : ν≤1+C/R) (φ f : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (h0 : ∀ x,1/2≤φ x) (h2 : ∀ x,φ x≤2) (hf : ∀ x,0≤f x)
    (L : ℕ) (hL : (L:ℝ)≤H*R) :
    (∑ s∈range L,(∑ x,walkEval G p s x f)/(Fintype.card V:ℝ)) ≤
      (L:ℝ)*4*Real.exp (C*H)*((∑ x,f x)/(Fintype.card V:ℝ)) := by
  let AVG := (∑ x,f x)/(Fintype.card V:ℝ)
  have hAVG : 0≤AVG := div_nonneg (sum_nonneg (fun x _ => hf x)) (by positivity)
  have he (s : ℕ) (hs : s∈range L) : (∑ x,walkEval G p s x f)/(Fintype.card V:ℝ)≤
      4*Real.exp (C*H)*AVG := by
    apply (average_private_walk_bound G p ν hp hν φ f hφ h0 h2 hf s).trans
    have hs' : (s:ℝ)≤L := by exact_mod_cast (mem_range.mp hs).le
    have hpow := TripleGenealogy.near_critical_pow_le ν C H R s hν hR hC hνU (hs'.trans hL)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hAVG
  have h := sum_le_sum he
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  exact h.trans_eq (by dsimp [AVG]; ring)

#print axioms average_private_walk_bound
#print axioms bounded_depth_average_private
end
end JSP960.CriticalQuery.FixedSample
