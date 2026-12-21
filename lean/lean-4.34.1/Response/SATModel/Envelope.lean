module

public import Response.SATModel.Fractions
@[expose] public section

/-!
# One row against an arbitrary probe

Calculate the Taylor row directly by three real geometric series and
their logarithmic primitives. Identification with the bounded form
uses density and uniqueness on the real interval.
-/
noncomputable section
namespace Response.SATModel.Field.Poles
open Real Finset
open scoped RealInnerProductSpace

def logRow (i : ℕ) (y : ℝ) := y^(i+1) / ((i:ℝ)+1)
def poleRow (i : ℕ) (y : ℝ) :=
  0.5^(i+1) - cold y ^ 2 * hot y ^ i - hot y * cold y * cold y ^ i
def envelopeRow (i : ℕ) (y : ℝ) :=
  0.16 * logRow i y + 0.84 * (logRow i (hot y) + logRow i (cold y) -
    2 * logRow i 0.5) + 0.16 * poleRow i y

variable {x y : ℝ}

theorem log_read (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun i => logRow i y * x^(i+1)) (-log (1-x*y)) := by
  have h := hit_mem hx hy
  have h' : |x*y| < 1 := by rw [abs_of_nonneg h.1]; exact h.2
  apply (hasSum_pow_div_log_of_abs_lt_one h').congr_fun
  intro i
  rw [logRow,mul_pow]
  ring

theorem fraction_read (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    HasSum (fun i : ℕ => a * y^i * x^(i+1)) (x*a/(1-x*y)) := by
  have h := hit_mem hx hy
  rw [div_eq_mul_inv]
  apply ((hasSum_geometric_of_lt_one h.1 h.2).mul_left (x*a)).congr_fun
  intro i
  rw [mul_pow,pow_succ]
  ring

theorem pole_read (hx : 0 < x) (hx' : x < 1) (p : Probe) :
    HasSum (fun i => poleRow i (lit p) * x^(i+1)) (linearCost (point x hx hx').val p.val) := by
  have h : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.le,hx'⟩
  have h₀ := fraction_read h (by norm_num : (0.5:ℝ) ∈ Set.Icc (0:ℝ) 1) 0.5
  have h₁ := fraction_read h (hot_mem (live p)) (cold (lit p)^2)
  have h₂ := fraction_read h (cold_mem (live p)) (hot (lit p)*cold (lit p))
  rw [linear_form,mul_assoc x (hot _)]
  apply ((h₀.sub h₁).sub h₂).congr_fun
  intro i
  unfold poleRow
  rw [pow_succ (0.5:ℝ)]
  ring

theorem row_read (hx : 0 < x) (hx' : x < 1) (p : Probe) :
    HasSum (fun i => envelopeRow i (lit p) * x^(i+1)) (ceiling (point x hx hx').val p.val) := by
  have h : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.le,hx'⟩
  have hl := log_read h (Set.Ico_subset_Icc_self (live p))
  have h₁ := log_read h (hot_mem (live p))
  have h₂ := log_read h (cold_mem (live p))
  have h₃ := log_read h (by norm_num : (0.5:ℝ) ∈ Set.Icc (0:ℝ) 1)
  have h₄ := pole_read hx hx' p
  have he : hitCost (point x hx hx').val p.val = -log (1-x*lit p) := by
    unfold hitCost
    rw [show 1-(point x hx hx').val.val=x from lit_point hx hx']
    rfl
  rw [ceiling,he,log_form]
  apply (((hl.mul_left 0.16).add (((h₁.add h₂).sub
    (h₃.mul_left 2)).mul_left 0.84)).add (h₄.mul_left 0.16)).congr_fun
  intro i
  unfold envelopeRow
  ring

theorem series_left (K : Form) (y : Space) (p : Probe) :
    HasSum (fun n => K (tick n) y * (lit p)^(n+1)) (K (atom p) y) := by
  have h := ((K.flip y).hasSum (ticks (atom p)))
  apply h.congr_fun
  intro n
  rw [map_smul,smul_eq_mul,coord_atom]
  exact mul_comm _ _

theorem tick_atom (i : ℕ) (p : Probe) : canopy (tick i) (atom p) = envelopeRow i (lit p) := by
  apply series_ext (f := fun k => canopy (tick k) (atom p))
    (g := fun k => envelopeRow k (lit p))
    (F := fun x => (if h : 0 < x ∧ x < 1 then ceiling (point x h.1 h.2).val p.val else 0)) _ _ i
  · intro x hx hx'
    have h := series_left canopy (atom p) (point x hx hx')
    rw [lit_point,canopy,envelope_tested.atom_pair] at h
    simpa only [dite_eq_left (And.intro hx hx')] using h
  · intro x hx hx'
    simpa only [dite_eq_left (And.intro hx hx')] using row_read hx hx' p

#print axioms tick_atom
end Response.SATModel.Field.Poles
