module

public import ERPriceProduct
@[expose] public section

/-! Conditional entropy for a record with unnormalized posterior
weights. The regularization cost only uses the number of possible
latent letters at the observed record. -/
noncomputable section
namespace Response.ERLower.Information
open Finset Real Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X]

def total (a : X → ℝ) := ∑ x, a x
def missing (a : X → ℝ) := cash (total a) - ∑ x, cash (a x)
def norm (a : X → ℝ) (x : X) := a x / total a

theorem norm_range {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (x : X) :
    norm a x ∈ Set.Icc (0:ℝ) 1 := by
  have hh : a x ≤ total a := single_le_sum (fun y _ => ha y) (mem_univ x)
  have nn := (ha x).trans hh
  exact ⟨div_nonneg (ha x) nn,div_le_one_of_le₀ hh nn⟩

theorem norm_mass {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) :
    (∑ x, norm a x) ≤ 1 := by
  unfold norm
  rw [← sum_div]
  exact div_le_one_of_le₀ le_rfl (sum_nonneg fun x _ => ha x)

theorem missing_eq {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) :
    missing a = ∑ x, a x * -log (norm a x) := by
  unfold missing cash
  rw [total,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rcases (ha x).eq_or_lt with h|h
  · simp [← h]
  have pos : 0 < total a := h.trans_le (single_le_sum (fun y _ => ha y) (mem_univ x))
  rw [norm,log_div h.ne' pos.ne',total]
  ring

theorem missing_upper {a r : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hr : ∀ x, 0 < r x) :
    missing a ≤ (∑ x, a x * -log (r x)) +
      total a * ((∑ x ∈ univ.filter (fun x => a x ≠ 0), r x) - 1) := by
  have step (x : X) : a x * -log (norm a x) ≤ a x * -log (r x) +
      (total a * (if a x ≠ 0 then r x else 0) - a x) := by
    rcases (ha x).eq_or_lt with hx|hx
    · simp [← hx]
    have pos : 0 < total a := hx.trans_le (single_le_sum (fun y _ => ha y) (mem_univ x))
    have ph : 0 < norm a x := div_pos hx pos
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hr x) ph)) hx.le
    rw [log_div (hr x).ne' ph.ne',mul_sub,mul_sub,show a x*(r x / norm a x) = total a*r x by
      unfold norm; field_simp] at hh
    rw [ite_eq_left hx.ne']
    linarith only [hh]
  rw [missing_eq ha]
  refine (sum_le_sum (fun x _ => step x)).trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,mul_sub,mul_one]
  rfl

end Response.ERLower.Information
