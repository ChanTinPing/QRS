module

public import ERStageStart
@[expose] public section

/-! Initial sizes are bounded by the reserve and three extra macros.
The boundary terms grow only logarithmically in the number of additions. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ}

def start (b h : ℕ) := h/b + 3

theorem start_bounds (hb : 0 < b) : h+2*b ≤ start b h * b ∧ start b h * b ≤ h+3*b := by
  have he := Nat.mod_add_div h b
  have lt := Nat.mod_lt h hb
  unfold start
  rw [Nat.add_mul, Nat.mul_comm (h/b)]
  omega

variable (P : Stages X b h)

def summed (n : ℕ) :=
  ∑ t ∈ range (n-start b h), increment μ P (start b h+t)

theorem sum_cost (n : ℕ) (hb : 0 < b) (hs : start b h ≤ n) :
    cost μ P n ≤ summed μ P n +
      (2*h+6*b:ℝ) * (1+2*log (2*(n*b:ℕ)+1:ℝ)) := by
  let s := start b h
  let T := n-s
  let L := log (2*(n*b:ℕ)+1:ℝ)
  have hl : 0 ≤ L := log_nonneg (le_add_of_nonneg_left (by positivity))
  have hs' : s+T=n := Nat.add_sub_of_le hs
  obtain ⟨floor,ceiling⟩ := start_bounds (h:=h) hb
  have bound := sum_le_sum (s:=range T) fun t _ =>
    cost_step μ P (s+t) ((show h+b ≤ s*b by unfold s; omega).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have tel : (∑ t ∈ range T, (cost μ P (s+t+1) - cost μ P (s+t))) =
      cost μ P n - cost μ P s := by
    simpa only [← Nat.add_assoc, Nat.add_zero,hs'] using sum_range_sub (fun t => cost μ P (s+t)) T
  rw [tel,sum_add_distrib] at bound
  have first : cost μ P s ≤ (2*h+6*b:ℝ) * L := by
    refine (cost_start μ P s).trans ?_
    have le : s*b ≤ n*b := Nat.mul_le_mul_right _ hs
    have sp : 0 < s*b := by unfold s; omega
    have up : (2*(s*b:ℕ):ℝ) ≤ 2*h+6*b := by
      exact_mod_cast (show 2*(s*b) ≤ 2*h+6*b by unfold s; omega)
    have cmp : log (2*(s*b:ℕ):ℝ) ≤ L := log_le_log (by positivity)
      (by exact_mod_cast (show 2*(s*b) ≤ 2*(n*b)+1 by omega))
    exact (mul_le_mul_of_nonneg_left cmp (by positivity)).trans (mul_le_mul_of_nonneg_right up hl)
  have last : (2*h+4*b:ℝ) * (1+log T) ≤ (2*h+6*b:ℝ) * (1+L) := by
    have t : log T ≤ L := by
      by_cases z : T = 0
      · simpa only [z,Nat.cast_zero, log_zero] using hl
      have g : n ≤ n*b := Nat.le_mul_of_pos_right _ hb
      exact log_le_log (by positivity) (by exact_mod_cast (show T ≤ 2*(n*b)+1 by omega))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl t) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (by positivity))
  have edge := (boundary_sum s T hb floor).trans last
  change _ ≤ (∑ t ∈ range T, increment μ P (s+t)) + (2*h+6*b:ℝ)*(1+2*L)
  linarith only [bound,edge,first]

#print axioms sum_cost
end Response.ERLower.Macro
