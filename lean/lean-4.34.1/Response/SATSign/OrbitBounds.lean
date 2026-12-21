module

public import Response.SATSign.OrbitData
public import Response.SATSign.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

namespace Response.SATSign
open Filter Finset
open scoped Topology

/-- Directed initialization of each stored power of 1/2. -/
theorem orbitInit_holds (i : ℕ) :
    (Box.mk (orbitScale / 2^i) (ceilDiv orbitScale (2^i))).Holds orbitScale
      (((2:ℝ)⁻¹)^i) := by
  have h : (0 : ℤ) < 2^i := by positivity
  have hl := floor_le_div orbitScale h
  have hh := div_le_ceil orbitScale h
  simp only [Box.Holds, Int.cast_pow, Int.cast_ofNat] at hl hh ⊢
  rw [inv_pow, ← div_eq_mul_inv]
  exact ⟨hl,hh⟩

/-- The *inward* rounded trial box lies within the output rational interval. -/
theorem orbitLimits_holds_rational {a b : ℤ} {x : ℝ}
    (h : (Box.mk (ceilDiv (a * orbitScale) 10000000000)
         (b * orbitScale / 10000000000)).Holds orbitScale x) :
    (Box.mk a b).Holds 10000000000 x := by
  have hD : (0 : ℝ) < (orbitScale : ℝ) := by exact_mod_cast (show 0 < orbitScale by decide)
  have hh : (0 : ℤ) < 10000000000 := by decide
  have h1 := (div_le_ceil (a*orbitScale) hh).trans h.1
  have h2 := h.2.trans (floor_le_div (b*orbitScale) hh)
  simp only [Int.cast_mul, Int.cast_ofNat] at h1 h2
  rw [Box.Holds]
  push_cast
  constructor
  · apply (mul_le_mul_iff_left₀ hD).mp
    have ht := (div_le_iff₀ (by norm_num : (0:ℝ)<10000000000)).mp h1
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ht
  · apply (mul_le_mul_iff_left₀ hD).mp
    have ht := (le_div_iff₀ (by norm_num : (0:ℝ)<10000000000)).mp h2
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ht

/-- Executable outward initialization, followed by an invariant-box argument.
The only analytic imports needed here are moment continuity as supplied by C. -/
theorem eventual_box_limit {u : ℕ → ℕ → ℝ} {m : ℕ → ℝ} {n₀ : ℕ}
    {d : ℤ} {xs : List (ℕ × Box)}
    (h0 : ∀ s ∈ xs, s.2.Holds d (u n₀ s.1))
    (hstep : ∀ n ≥ n₀, (∀ s ∈ xs, s.2.Holds d (u n s.1)) →
         ∀ s ∈ xs, s.2.Holds d (u (n+1) s.1))
    (hlim : ∀ s ∈ xs, Tendsto (fun n => u n s.1) atTop (𝓝 (m s.1))) :
    ∀ s ∈ xs, s.2.Holds d (m s.1) := by
  have hh : ∀ n ≥ n₀, ∀ s ∈ xs, s.2.Holds d (u n s.1) :=
    Nat.le_induction h0 (fun n hn ih => hstep n hn ih)
  intro s hs
  have hp : Tendsto (fun n => (d : ℝ)*u n s.1) atTop (𝓝 ((d : ℝ)*m s.1)) :=
    tendsto_const_nhds.mul (hlim s hs)
  have hbox := eventually_atTop.2 ⟨n₀,fun n hn => hh n hn s hs⟩
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hp (hbox.mono fun _ h => h.1),
         le_of_tendsto_of_tendsto hp tendsto_const_nhds (hbox.mono fun _ h => h.2)⟩

/-- The single inverse-moment budget controls squared tails with factor 1/2.
The product-moment hypothesis comes from Cauchy–Schwarz. -/
theorem squared_tail_finite {c : ℕ → ℝ} (h : ℕ)
    (h0 : 0 ≤ c h) (hm : Antitone c)
    (hcs : ∀ j : ℕ, (c (h+j+1))^2 ≤ c h * c (h+2*j+2))
    (n : ℕ) :
    2 * (∑ j ∈ range n,(c (h+j+1))^2) ≤ c h * ∑ j ∈ range (2*n), c (h+j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ]
    have hm' : c (h+2*n+2) ≤ c (h+2*n+1) := hm (by omega)
    have hp := mul_le_mul_of_nonneg_left hm' h0
    rw [show h + (2*n+1) + 1 = h+2*n+2 by omega]
    simp only [mul_add]
    linarith [hcs n]

end Response.SATSign
