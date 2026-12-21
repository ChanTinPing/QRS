module

public import Response.ER.Endpoints
@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

/-- Dual Lipschitz bounds suffice for weak convergence on the compact interval. -/
theorem gap_convergence {P : Law} {R : ℕ → Law} {c : ℝ} (hc : 0 ≤ c) (hlt : c < 1)
    (h : ∀ n : ℕ, Gap (R n) P (c^n * 2)) : Tendsto R atTop (𝓝 P) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro Q hQ
  apply gap_unique (c := 0) le_rfl zero_lt_one
  intro C _ _ f L hL hf hl
  rw [zero_mul,mul_zero]
  let H (A : Law) := |(∫ x, f x ∂A.toMeasure) - ∫ x, f x ∂P.toMeasure|
  have hcont : Continuous H :=
    ((ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f hf))).sub continuous_const).abs
  change H Q ≤ 0
  by_contra! hp
  have h₁ := hQ.frequently (hcont.continuousAt.eventually
    (lt_mem_nhds (show H Q/2 < H Q by linarith)))
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hlt).mul_const (2:ℝ)).const_mul L
  have h₂ := lim.eventually (gt_mem_nhds (show L*(0*2) < H Q/2 by linarith))
  obtain ⟨n,hn,h'⟩ := (h₁.and_eventually h₂).exists
  exact hn.not_ge ((h n f L hL hf hl).trans h'.le)

theorem iteration (hk : 10000 ≤ k) (hd : d ∈ Icc (left k) (right k))
    (h : 0 < d) (P : Law) (hp : P ∈ tests k)
    (hf : P = transform (by omega : 2 ≤ k) h.le P) (Q : Law) (hq : Q ∈ tests k) :
    Tendsto (fun n : ℕ => (transform (by omega : 2 ≤ k) h.le)^[n] Q) atTop (𝓝 P) := by
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨_,hb,hc⟩ := window_bound hx hd.1 hd.2
  let T := transform (by omega : 2 ≤ k) h.le
  let c := contraction k d (2/((k:ℝ)-1))
  have hn : 0 ≤ c := by
    have : 0 < (k:ℝ)-1 := by linarith
    unfold c contraction; positivity
  have hi (n : ℕ) : T^[n] Q ∈ tests k ∧ Gap (T^[n] Q) P (c^n * 2) := by
    induction n with
    | zero => simpa using And.intro hq (gap_initial Q P)
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      refine ⟨invariant (by omega) h.le hb ih.1,?_⟩
      have ht := transform_gap (by omega : 3 ≤ k) h.le ih.2 (by positivity) ih.1 hp
      rw [← hf] at ht
      exact ht
  exact gap_convergence hn hc (fun n => (hi n).2)
end Response.ER
