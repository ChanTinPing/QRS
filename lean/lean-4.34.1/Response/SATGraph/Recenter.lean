module

public import Response.SATGraph.Shannon
public import Response.SATGraph.Offers
@[expose] public section

/-!
# Exact calibration without changing the address law

For an empirical posterior table on addresses of law μ the average
posterior may differ slightly from the target letter law p. One
address-independent correction vector restores p exactly. This keeps
the same product reference measure for every subsequent test.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {I A : Type} [Fintype I] [Fintype A] (μ : Probe.Law I)
    (p : Probe.Law A)

structure Centered (μ : Probe.Law I) (p : Probe.Law A) where
  row : I → Probe.Law A
  cal : ∀ a, avg μ (fun i => (row i).w a) = p.w a

namespace Centered

variable (P : I → Probe.Law A) (θ : ℝ)

structure Room : Prop where
  lo : 0 ≤ θ
  hi : θ ≤ 1
  mass : ∀ a, (1-θ) * avg μ (fun i => (P i).w a) ≤ p.w a

theorem Room.of_upper {ρ p₀ : ℝ} (hρ : 0 ≤ ρ) (h₀ : 0 < p₀)
    (hp : ∀ a, p₀ ≤ p.w a) (h : ∀ a, avg μ (fun i => (P i).w a) ≤ p.w a + ρ) :
    Room μ p P (ρ/(ρ+p₀)) := by
  have hd := add_pos_of_nonneg_of_pos hρ h₀
  have h₁ : ρ/(ρ+p₀) ≤ 1 := by rw [div_le_iff₀ hd]; linarith
  refine ⟨by positivity,h₁,?_⟩
  intro a
  refine (mul_le_mul_of_nonneg_left (h a) (sub_nonneg.mpr h₁)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (hp a) hρ]

def remainder (a : A) := p.w a - (1-θ) * avg μ (fun i => (P i).w a)

theorem mass_remainder : (∑ a, remainder μ p P θ a) = θ := by
  simp only [remainder,sum_sub_distrib,← Finset.mul_sum,
    ← avg_sum μ (fun i a => (P i).w a),Probe.Law.total,avg_const]
  ring

variable (h : Room μ p P θ)

include h in
theorem cap (a : A) : remainder μ p P θ a ≤ θ := by
  refine le_trans ?_ (mass_remainder μ p P θ).le
  exact single_le_sum (f:=remainder μ p P θ) (fun j _ => sub_nonneg.mpr (h.mass j))
    (mem_univ _)

def correct : Centered μ p where
  row i :=
    { w := fun a => (1-θ)*(P i).w a + remainder μ p P θ a
      nonneg := fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr h.hi) ((P i).nonneg a))
        (sub_nonneg.mpr (h.mass a))
      total := by
        rw [sum_add_distrib,← Finset.mul_sum,Probe.Law.total,mass_remainder]
        ring }
  cal a := by
    simp only [Probe.add,Probe.scale,avg_const,remainder]
    ring

theorem distance (i : I) (a : A) :
    |(P i).w a - ((correct μ p P θ h).row i).w a| ≤ θ := by
  change |(P i).w a - ((1-θ)*(P i).w a + remainder μ p P θ a)| ≤ θ
  have h₀ : 0 ≤ remainder μ p P θ a := sub_nonneg.mpr (h.mass a)
  have h₁ : 0 ≤ θ*(P i).w a := mul_nonneg h.lo ((P i).nonneg _)
  have h₂ := mul_le_of_le_one_right h.lo (max_one (P i) a)
  rw [abs_le]
  constructor <;> linarith [cap μ p P θ h a]

theorem event (i : I) (S : Finset A) :
    |(∑ a ∈ S, (P i).w a) - (∑ a ∈ S, ((correct μ p P θ h).row i).w a)| ≤ θ := by
  let U := ∑ a ∈ S, (P i).w a
  let V := ∑ a ∈ S, remainder μ p P θ a
  have h₀ : 0 ≤ V := sum_nonneg (fun j _ => sub_nonneg.mpr (h.mass j))
  have h₁ : V ≤ θ := (sum_le_sum_of_subset_of_nonneg (f:=remainder μ p P θ)
    (subset_univ S) (fun j _ _ => sub_nonneg.mpr (h.mass j))).trans_eq (mass_remainder _ _ _ _)
  have h₂ : 0 ≤ θ*U := mul_nonneg h.lo (sum_nonneg (fun j _ => (P i).nonneg j))
  have h₃ : θ*U ≤ θ := mul_le_of_le_one_right h.lo
    ((sum_le_sum_of_subset_of_nonneg (f:=(P i).w) (subset_univ S)
      (fun j _ _ => (P i).nonneg j)).trans_eq (P i).total)
  simp only [correct,sum_add_distrib,← Finset.mul_sum]
  change |U - ((1-θ)*U + V)| ≤ θ
  rw [abs_le]
  constructor <;> linarith

end Centered
end Response.SATGraph
