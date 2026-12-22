module

public import CriticalQueryPerronPrivateRows
public import CriticalQueryTriplePrivateMixing
public import CriticalQueryPredictableRareStop
@[expose] public section

/-!
# A genuine occurrence path sums to the real host walk matrix
The one-path weight is the weight of distinct private coordinates along
a genealogy path. Point-to-point count and an arbitrary endpoint payoff
are the same finite identity. Longer marked shapes must collect distinct
coordinates first; this lemma does not independently resample shared legs.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
variable {V : Type*} [Fintype V]
noncomputable section

def terminalLabel : (s : ℕ) → V → Path V s → V
  | 0,x,_ => x
  | s+1,_,w => terminalLabel s w.1 w.2

def walkWeight (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    (s : ℕ) → V → Path V s → ℝ
  | 0,_,_ => 1
  | s+1,x,w => if G.Adj x w.1 then p*walkWeight G p s w.1 w.2 else 0

omit [Fintype V] in
theorem walkWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (hp : 0≤p) :
    ∀ (s : ℕ) (x : V) (w : Path V s), 0≤walkWeight G p s x w := by
  intro s
  induction s with
  | zero => intro x w; simp [walkWeight]
  | succ s ih =>
    intro x w
    simp only [walkWeight]
    split
    · exact mul_nonneg hp (ih w.1 w.2)
    · exact le_rfl

theorem walk_payoff_eq_iterate (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f : V → ℝ) (s : ℕ) (x : V) :
    (∑ w : Path V s, walkWeight G p s x w * f (terminalLabel s x w)) =
      (hostStep G p)^[s] f x := by
  induction s generalizing x with
  | zero =>
    change (∑ _w : PUnit, (1:ℝ)*f x) = f x
    simp
  | succ s ih =>
    change (∑ w : V×Path V s,
        (if G.Adj x w.1 then p*walkWeight G p s w.1 w.2 else 0) *
          f (terminalLabel s w.1 w.2)) = _
    rw [Function.iterate_succ_apply',Fintype.sum_prod_type]
    have hrow (y : V) :
        (∑ w : Path V s,
            (if G.Adj x y then p*walkWeight G p s y w else 0)*f (terminalLabel s y w)) =
          if G.Adj x y then p*((hostStep G p)^[s] f y) else 0 := by
      by_cases h : G.Adj x y
      · simp only [h,ite_true,mul_assoc,← mul_sum,ih]
      · simp [h]
    simp only [hrow]
    unfold hostStep neighbors hostHits
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;> simp [h]

variable [DecidableEq V]

theorem walk_payoff_endpoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f : V → ℝ) (s : ℕ) (x : V) :
    (∑ w : Path V s, walkWeight G p s x w * f (terminalLabel s x w)) =
      ∑ y, (hostStep G p)^[s] (rowSeed y) x * f y := by
  have hh (w : Path V s) :
      f (terminalLabel s x w) = ∑ y, rowSeed y (terminalLabel s x w)*f y := by
    unfold rowSeed
    simp only [ite_mul,one_mul,zero_mul]
    simp
  simp_rw [← walk_payoff_eq_iterate]
  simp_rw [hh,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl fun w _ => by ring

/-- Directly consumes the clean mixed leg (one of three marked endpoints)
at the true terminal-host triple codegree cost ΔB/N, not B per occurrence.
The argument after choosing the initial label is deterministic. -/
theorem mixed_private_path_triple (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν ω : ℝ) (φ : V → ℝ) (hφpos : 0 < hostDot φ φ) (hν : 0≤ν) (hω : 0≤ω)
    (hφ : ∀ x, hostStep G p φ x = ν*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (hφ0 : ∀ x, 0≤φ x) (hφ2 : ∀ x, φ x≤2)
    (N Δ B : ℝ) (hN : 0<N) (hnorm : N ≤ hostDot φ φ) (hΔ : 0≤Δ)
    (hdeg : ∀ z, degreeReal G z≤Δ)
    (s : ℕ) (hmix : ω^s≤ν^s/N) (a x y : V) (hxy : x≠y) (hB : codegreeOff G x y≤B) :
    (∑ w : Path V s, walkWeight G p s a w * thirdCodegree G x y (terminalLabel s a w)) ≤
      (5*ν^s/N)*Δ*B := by
  rw [walk_payoff_endpoint]
  exact mixed_third_endpoint_bound G x y a hxy
    (fun w z => (hostStep G p)^[s] (rowSeed z) w) _ _ _
    (by positivity) hΔ (fun z => perron_row_long_upper G p ν ω φ hφpos hν hω hφ hcontract
      s a z N hN hnorm (hφ0 a) (hφ2 a) (hφ2 z) hmix) hdeg hB

#print axioms walk_payoff_eq_iterate
#print axioms mixed_private_path_triple
end
end JSP960.CriticalQuery.FixedSample
