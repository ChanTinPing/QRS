module

public import Response.Cube.Normalize
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube

variable {d : ℕ}
def early (ω : Outcome d) := terminal (normalized ω) ∩ ω.2
def late (ω : Outcome d) := terminal (normalized ω) \ ω.2

def miss (x : Vertex d) (I : Finset (Fin d)) (ω : Outcome d) : Prop :=
  (∀ i ∈ I, side x i ∉ ω.2) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      side (flip x i) j ∈ early ω → side (flip x j) i ∉ early ω

theorem star_miss (x : Vertex d) (I : Finset (Fin d)) (ω : Outcome d)
    (h : I ⊆ directions (late ω) x) : miss x I ω := by
  have aux : ∀ i ∈ I, side x i ∈ terminal (normalized ω) ∧ side x i ∉ ω.2 :=
    fun i hi => mem_sdiff.mp (mem_filter.mp (h hi)).2
  have sub : I ⊆ directions (terminal (normalized ω)) x :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(aux i hi).1⟩
  exact ⟨fun i hi => (aux i hi).2, fun _ hi _ hj =>
    no_pair _ _ inter_subset_left _ _ sub hi hj⟩

def candidates (d t : ℕ) : Finset (Finset (Fin d)) := univ.powersetCard t

def defects (t : ℕ) (ω : Outcome d) : ℕ :=
  ∑ x : Vertex d, ∑ I ∈ candidates d t, if miss x I ω then 1 else 0

theorem late_bound (t : ℕ) (ω : Outcome d) :
    (late ω).card ≤ 2^d * t + d * defects t ω := by
  have hv : Fintype.card (Vertex d) = 2^d := by simp [Vertex]
  apply (bound_edges _).trans
  unfold defects
  rw [← hv, ← card_univ, ← smul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : t ≤ (directions (late ω) x).card
  · obtain ⟨I,hI,hi⟩ := exists_subset_card_eq h
    have ic : I ∈ candidates d t := mem_powersetCard.mpr ⟨subset_univ _,hi⟩
    have hm := star_miss x I ω hI
    have h1 : 1 ≤ ∑ J ∈ candidates d t, if miss x J ω then 1 else 0 := by
      rw [← card_filter]
      exact card_pos.mpr ⟨I,mem_filter.mpr ⟨ic,hm⟩⟩
    have h2 := card_le_univ (directions (late ω) x)
    rw [Fintype.card_fin] at h2
    exact h2.trans (le_add_left (Nat.le_mul_of_pos_right d h1))
  · exact le_add_right (le_of_not_ge h)

theorem split_card (ω : Outcome d) :
    (early ω).card + (late ω).card = (terminal (normalized ω)).card := by
  exact card_inter_add_card_sdiff _ _

/-- The permutation used for evaluation is uniform. No independence of the two coordinates
is assumed. -/
structure Sampling (d : ℕ) where
  E : (Outcome d → ℝ) →ₗ[ℝ] ℝ
  mono : Monotone E
  unit : E (fun _ => 1) = 1
  marginal : ∀ P : Order d → Prop, E (fun ω => if P (normalized ω) then 1 else 0) = prob d P

theorem mean_defects (S : Sampling d) (t : ℕ) (η : ℝ)
    (hm : ∀ x, ∀ I ∈ candidates d t,
      S.E (fun ω => if miss x I ω then 1 else 0) ≤ η) :
    S.E (fun ω => (defects t ω : ℝ)) ≤ (2:ℝ)^d * d.choose t * η := by
  let A := fun (x : Vertex d) (I : Finset (Fin d)) (ω : Outcome d) =>
    if miss x I ω then (1:ℝ) else 0
  have eq : (fun ω : Outcome d => (defects t ω : ℝ)) =
      ∑ x : Vertex d, ∑ I ∈ candidates d t, A x I := by
    funext ω
    simp [defects, A, Finset.sum_apply]
  rw [eq, map_sum]
  calc
    _ ≤ ∑ _x : Vertex d, ∑ _I ∈ candidates d t, η := by
      apply sum_le_sum
      intro x _
      rw [map_sum]
      exact sum_le_sum (hm x)
    _ = _ := by simp [candidates, Vertex, mul_assoc]

def window (d : ℕ) (a b : ℝ) (π : Order d) : Prop :=
  a ≤ ((terminal π).card : ℝ) ∧ ((terminal π).card : ℝ) ≤ b

def risk (μ : ℝ) (ω : Outcome d) : ℝ :=
  (((early ω).card : ℝ) - μ)^2 / (μ/2)^2

theorem terminal_pointwise (t : ℕ) (μ a b : ℝ) (hp : 0 < μ)
    (ha : a ≤ μ/2) (hb : 2*μ + (2:ℝ)^d * t + μ ≤ b) (ω : Outcome d) :
    (1:ℝ) - (if window d a b (normalized ω) then 1 else 0) ≤
      risk μ ω + (d:ℝ) / μ * (defects t ω : ℝ) := by
  have h0 : 0 ≤ risk μ ω := by unfold risk; positivity
  have h1 : 0 ≤ (d:ℝ) / μ * (defects t ω : ℝ) := by positivity
  by_cases h : window d a b (normalized ω)
  · rw [ite_eq_left h,sub_self]
    exact add_nonneg h0 h1
  rw [ite_eq_right h,sub_zero]
  by_contra! ht
  have r : risk μ ω < 1 := by linarith
  unfold risk at r
  rw [div_lt_iff₀ (by positivity)] at r
  have f : (d:ℝ) / μ * (defects t ω : ℝ) < 1 := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at f
  have e1 : μ/2 ≤ ((early ω).card : ℝ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hp.le]
  have e2 : ((early ω).card : ℝ) ≤ 2*μ := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hp.le]
  have split : ((early ω).card : ℝ) + (late ω).card = (terminal (normalized ω)).card :=
    by exact_mod_cast split_card ω
  have hl : ((late ω).card : ℝ) ≤ (2:ℝ)^d * t + d * (defects t ω : ℝ) :=
    by exact_mod_cast late_bound t ω
  apply h
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (late ω).card], by linarith⟩

theorem terminal_probability (S : Sampling d) (t : ℕ) (μ a b η : ℝ) (hp : 0 < μ)
    (ha : a ≤ μ/2) (hb : 2*μ + (2:ℝ)^d * t + μ ≤ b)
    (hm : ∀ x, ∀ I ∈ candidates d t,
      S.E (fun ω => if miss x I ω then 1 else 0) ≤ η) :
    1 - (S.E (risk μ) + (d:ℝ) / μ * ((2:ℝ)^d * d.choose t * η)) ≤
      prob d (window d a b) ∧ prob d (window d a b) ≤ 1 := by
  let G := fun ω : Outcome d => if window d a b (normalized ω) then (1:ℝ) else 0
  let D := fun ω : Outcome d => (defects t ω : ℝ)
  have hg : S.E G = prob d (window d a b) := S.marginal _
  have aux : (fun _ => (1:ℝ)) - G ≤ risk μ + ((d:ℝ)/μ) • D :=
    terminal_pointwise t μ a b hp ha hb
  have h := S.mono aux
  rw [map_sub, S.unit, hg, map_add, map_smul,smul_eq_mul] at h
  have m : S.E D ≤ _ := mean_defects S t η hm
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (d:ℝ)/μ)]
  · rw [← hg,← S.unit]
    apply S.mono
    intro ω
    simp only [G]
    split <;> norm_num

/-- Quantitative estimates sufficient for the final limit. -/
theorem terminal_limit {c C : ℝ} (hc : 0 < c) (hC : c < C)
    (S : ∀ d, Sampling d) (t : ℕ → ℕ) (μ η : ℕ → ℝ)
    (hp : ∀ᶠ d in atTop, 0 < μ d)
    (ha : ∀ᶠ d in atTop, c * scale d ≤ μ d / 2)
    (hb : ∀ᶠ d in atTop, 2*μ d + (2:ℝ)^d * t d + μ d ≤ C * scale d)
    (hm : ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (t d),
      (S d).E (fun ω => if miss x I ω then 1 else 0) ≤ η d)
    (he : Tendsto (fun d => (S d).E (risk (μ d))) atTop (nhds 0))
    (hl : Tendsto (fun d : ℕ => (d:ℝ) / μ d * ((2:ℝ)^d * d.choose (t d) * η d))
      atTop (nhds 0)) : JohnsonPinto := by
  refine ⟨c,C,hc,hC,?_⟩
  have aux := (tendsto_const_nhds (x := (1:ℝ))).sub (he.add hl)
  rw [zero_add,sub_zero] at aux
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' aux tendsto_const_nhds
  · filter_upwards [hp,ha,hb,hm] with d h1 h2 h3 h4
    exact (terminal_probability (S d) (t d) (μ d) _ _ (η d) h1 h2 h3 h4).1
  · filter_upwards [hp,ha,hb,hm] with d h1 h2 h3 h4
    exact (terminal_probability (S d) (t d) (μ d) _ _ (η d) h1 h2 h3 h4).2

end Response.Cube
