module

public import RegularRaw
public import Response.Regular.Uniform
@[expose] public section

/-! A socket-dependent witness needs no averaging at a fixed graph.
Every positive configuration projects to a colourable graph. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit
open Equiv SimpleGraph

abbrev Config (d n : ℕ) := Perm (socket n d)

section OneSize
variable {d n : ℕ} (τ : socket n d → socket n d)

def simpleWeight (σ : Config d n) : ℝ :=
  if ∃ G, realizes G (mate τ σ) then (Fintype.card (Config d n) : ℝ)⁻¹ else 0

theorem weight_nonneg (σ : Config d n) : 0 ≤ simpleWeight τ σ := by
  unfold simpleWeight
  split <;> positivity

private theorem unique_graph {G H : SimpleGraph (Fin n)} {f : socket n d → socket n d}
    (h : realizes G f) (g : realizes H f) : G = H := by
  ext v w
  exact (h.2.2 v w).trans (g.2.2 v w).symm

private def contribution (σ : Config d n) (G : SimpleGraph (Fin n)) : ℝ :=
  if realizes G (mate τ σ) then (Fintype.card (Config d n) : ℝ)⁻¹ else 0

private theorem sum_contribution (σ : Config d n) :
    ∑ G, contribution τ σ G = simpleWeight τ σ := by
  unfold simpleWeight
  split
  next h =>
    obtain ⟨G,hG⟩ := h
    rw [sum_eq_single G]
    · simp [contribution,hG]
    · exact fun H _ h => ite_eq_right fun hH => h (unique_graph hH hG)
    · simp
  next h =>
    exact sum_eq_zero fun G _ => ite_eq_right fun hG => h ⟨G,hG⟩

private theorem graph_sum (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G, graphMass τ G * f G = ∑ σ : Config d n, ∑ G, contribution τ σ G * f G := by
  rw [sum_comm (s := (univ : Finset (Config d n)))]
  apply sum_congr rfl
  intro G _
  rw [← sum_mul]
  simp only [graphMass, div_eq_mul_inv, sum_mul, ite_mul, one_mul, zero_mul, contribution]

theorem total_eq : ∑ G, graphMass τ G = ∑ σ, simpleWeight τ σ := by
  simpa only [mul_one, sum_contribution] using graph_sum τ (fun _ => 1)

theorem cdf_bounds (ti : Function.Involutive τ) (tf : ∀ i, τ i ≠ i)
    {k : ℕ} (Y : Config d n → ℝ)
    (sound : ∀ σ G, realizes G (mate τ σ) → Y σ ≠ 0 → G.Colorable k)
    (hp : 0 < ∑ σ, simpleWeight τ σ) :
    1 - zeroProb (simpleWeight τ) Y / (∑ σ, simpleWeight τ σ) ≤ cdf d k n ∧
    cdf d k n ≤ 1 := by
  let f (G : SimpleGraph (Fin n)) : ℝ := if G.Colorable k then 1 else 0
  have he : cdf d k n = (∑ σ, ∑ G, contribution τ σ G * f G) / (∑ σ, simpleWeight τ σ) := by
    rw [← graph_sum, ← total_eq, graph_conditioned ti tf]
    simp [f, cdf]
  rw [he]
  constructor
  · rw [← div_self hp.ne', ← sub_div, div_le_div_iff_of_pos_right hp, zeroProb,
      ← sum_sub_distrib]
    apply sum_le_sum
    intro σ _
    rw [← sum_contribution, sum_mul, ← sum_sub_distrib]
    apply sum_le_sum
    intro G _
    by_cases h : realizes G (mate τ σ)
    · by_cases hz : Y σ = 0
      · simp only [hz, ite_true, mul_one, sub_self]
        exact mul_nonneg (by simp [contribution,h]) (by unfold f; split <;> norm_num)
      · simp [hz, f, sound σ G h hz]
    · simp [contribution,h]
  · rw [div_le_one hp]
    apply sum_le_sum
    intro σ _
    rw [← sum_contribution]
    apply sum_le_sum
    intro G _
    exact mul_le_of_le_one_right (by unfold contribution; split <;> positivity)
      (by unfold f; split <;> norm_num)

end OneSize

variable {d k : ℕ} (τ : (n : ℕ) → socket n d → socket n d)
    (Y : (n : ℕ) → Config d n → ℝ)
    (X : (m n : ℕ) → Config d n → Fin m → ℕ)

def restricted (n : ℕ) := simpleWeight (τ n)

/-- The transfer uses the actual distribution of uniform labelled
simple regular graphs. The witness need not descend to a graph statistic. -/
theorem socket_limit
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (sound : ∀ᶠ n in admissible d, ∀ σ G, realizes G (mate (τ n) σ) →
      Y n σ ≠ 0 → G.Colorable k)
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V)
    (base : ∀ m x, Tendsto (fun n => cell (restricted τ n) (X m n) x) (admissible d)
      (𝓝 (p * atom (firstN r m) x)))
    (bias : ∀ m x, Tendsto (fun n => biased (restricted τ n) (Y n) (X m n) x) (admissible d)
      (𝓝 (c * atom (fun i => firstN r m i * firstN a m i) x)))
    (upper : ∀ z > c^2 / p * exp V, ∀ᶠ n in admissible d, second (restricted τ n) (Y n) < z) :
    Tendsto (cdf d k) (admissible d) (𝓝 1) := by
  have ht := mass_limit (restricted τ) X base
  have h := raw_conditioning (restricted τ) Y X (fun n => weight_nonneg (τ n))
    hp hc hr hk ha sum base bias upper
  have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub h
  rw [sub_zero] at hl
  have hb := (pairs.and (sound.and (ht.eventually (lt_mem_nhds hp)))).mono
    fun n hn => cdf_bounds (τ n) hn.1.1 hn.1.2 (Y n) hn.2.1 hn.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

#print axioms socket_limit
end Response.Regular.PairingLimit
