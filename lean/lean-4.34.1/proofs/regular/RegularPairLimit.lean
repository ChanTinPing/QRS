module

public import RegularPruned
public import RegularShort
public import RegularRates
@[expose] public section

/-! A pairing-space criterion for the positive side of the regular
colouring problem. Only the unscreened laws need factorial limits. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit
open SimpleGraph

variable {d k : ℕ} (τ : (n : ℕ) → socket n d → socket n d)
    (X : (m n : ℕ) → Config d n → Fin m → ℕ)
    (E : Ensemble) (project : (n : ℕ) → E.Sample n → Config d n)

def ordinaryMoments : Prop :=
  ∀ m, FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
    (fun n σ => Sum.elim (short (mate (τ n) σ)) (X m n σ))
    (Sum.elim (fun i : Fin 2 => cycleRate ((d:ℝ)-1) i.val)
      (fun i : Fin m => cycleRate ((d:ℝ)-1) (i.val+2))) (admissible d)

def witness (C : ℝ) (n : ℕ) (σ : Config d n) :=
  C * E.fibre project n σ * (Fintype.card (Config d n) : ℝ)

/-- Pairs of surviving assignments on the same permutation. -/
def pairCost (C : ℝ) (n : ℕ) :=
  C^2 * (Fintype.card (Config d n) : ℝ) * ∑ σ, (E.fibre project n σ)^2

private theorem witness_pos {C : ℝ} {n : ℕ} {σ : Config d n}
    (h : witness E project C n σ ≠ 0) : ∃ ω, E.keep n ω ∧ project n ω = σ := by
  by_contra! hbad
  apply h
  have he : E.fibre project n σ = 0 := by
    refine sum_eq_zero fun ω _ => ?_
    by_cases h : E.keep n ω
    · exact ite_eq_right (hbad ω h)
    · simp [Ensemble.kept,h]
  rw [witness, he, mul_zero, zero_mul]

private theorem pair_bound (C : ℝ) (n : ℕ) :
    second (restricted τ n) (witness E project C n) ≤ pairCost E project C n := by
  unfold second pairCost
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  unfold restricted simpleWeight witness
  split
  · have h : 0 < (Fintype.card (Config d n) : ℝ) := by positivity
    apply le_of_eq
    field_simp
  · rw [zero_mul]
    positivity

/-- This avoids transferring a tilted count to an arbitrary choice of
socket ordering. The two-assignment estimate pays no long-cycle tail. -/
theorem colourable_of_pairings
    (hd : 3 ≤ d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (raw : ordinaryMoments τ X)
    (valid : ∀ᶠ n in admissible d, ∀ ω, E.keep n ω →
      ∃ G, realizes G (mate (τ n) (project n ω)) ∧ G.Colorable k)
    {I : Type} [Fintype I] (x : I → ℝ) (b : ℕ → ℝ)
    (spec : ∀ i j, |((d:ℝ)-1)*x i*x j| < 1)
    (part : ∀ j, 0 ≤ b j ∧ b j ≤ 1 + traceExcess x j)
    (cycle : ∀ i, 0 < allowed x b (i+2))
    (hs : Summable (fun i => cycleRate ((d:ℝ)-1) i * b i))
    {C₁ C₂ : ℝ} (hc : 0 < C₁)
    (ratio : C₂ / C₁^2 = exp (-log (pairDet ((d:ℝ)-1) x)/2))
    (single : E.Joint project X (fun i => cycleRate ((d:ℝ)-1) (i+2) * allowed x b (i+2))
      (firstBan ((d:ℝ)-1) x b) (admissible d))
    (tail : E.Tail (admissible d))
    (F : Ensemble) (both : F.Moments (bothBan ((d:ℝ)-1) x b) (admissible d))
    (err : ℕ → ℝ) (he : Tendsto err (admissible d) (𝓝 0))
    (bound : ∀ᶠ n in admissible d, pairCost E project C₁ n ≤
      C₂ * (∑ ω, F.kept n ω) + err n) :
    Tendsto (cdf d k) (admissible d) (𝓝 1) := by
  let D := (d:ℝ)-1
  have hD : 2 ≤ D := by
    unfold D
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc₂ : 0 < C₂ := by
    rw [(div_eq_iff (by positivity)).mp ratio]
    positivity
  have h₁ := hs.hasSum
  have h₂ := (either_summable D x b hD spec part hs).hasSum
  have hv := remaining_series D x spec b h₁ h₂
  obtain ⟨κ,hκ,hl⟩ := uniform_floor (r := fun i => cycleRate D (i+2))
    (a := fun i => allowed x b (i+2)) (fun i => rate_lower hD _) cycle hv
  have hcount : ∀ᶠ n in admissible d, ∀ σ, restricted τ n σ * witness E project C₁ n σ =
      C₁ * E.fibre project n σ := by
    filter_upwards [valid] with n hn σ
    have hh : 0 < (Fintype.card (Config d n) : ℝ) := by positivity
    by_cases h : witness E project C₁ n σ = 0
    · rw [h, mul_zero]
      exact ((mul_eq_zero.mp h).resolve_right hh.ne').symm
    obtain ⟨ω,hw,hp⟩ := witness_pos E project h
    obtain ⟨G,hg,_⟩ := hn ω hw
    rw [hp] at hg
    unfold restricted simpleWeight witness
    rw [ite_eq_left (show ∃ G, realizes G (mate (τ n) σ) from ⟨G,hg⟩)]
    field_simp
  have hy := E.biased_limit project X (first_sum D x b h₁) single tail _ _ _ hcount
  have hp := F.second_upper (both_sum D x b h₂) both hc₂ err he (restricted τ)
    (witness E project C₁) (bound.mono fun n h => (pair_bound τ E project C₁ n).trans h)
  rw [← cancel D x b hc ratio] at hp
  refine socket_limit τ (witness E project C₁) X pairs ?_ (exp_pos _) (mul_pos hc (exp_pos _))
    (fun i => zero_le_one.trans (rate_lower hD _)) hκ hl hv
    (fun m => short_limit τ (X m) pairs (raw m)) hy hp
  filter_upwards [valid] with n hn σ G hg h
  obtain ⟨ω,hw,hp⟩ := witness_pos E project h
  obtain ⟨H,hh,hc'⟩ := hn ω hw
  rw [hp] at hh
  have heq : H = G := by
    ext v w
    exact (hh.2.2 v w).trans (hg.2.2 v w).symm
  exact heq ▸ hc'

#print axioms colourable_of_pairings
end Response.Regular.PairingLimit
