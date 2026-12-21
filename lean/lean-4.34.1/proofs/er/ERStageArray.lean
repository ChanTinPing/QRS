module

public import ERStageWindow
public import ERStageSum
@[expose] public section

/-! A late array of comparisons with a uniformly chosen number of pins.
The start can be any sublinear initial segment containing the reserve. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ} (P : Stages X b h)

variable (f : Pins X b h)

def allowance (s L : ℕ) :=
  (2*(s*b:ℕ):ℝ)*log (2*(s*b:ℕ):ℝ) + (2*h+4*b:ℝ)*(1+log L)

theorem initial_cost (s L : ℕ) (hb : 0 < b) (hs : h+2*b ≤ s*b) :
    cost μ P (s+L) ≤ (∑ j ∈ range L, increment μ P (s+j)) + allowance (b:=b) (h:=h) s L := by
  have bound := sum_le_sum (s:=range L) fun j _ =>
    cost_step μ P (s+j) ((show h+b ≤ s*b by omega).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have tel : (∑ j ∈ range L, (cost μ P (s+j+1) - cost μ P (s+j))) =
      cost μ P (s+L) - cost μ P s := by
    simpa only [← Nat.add_assoc, Nat.add_zero] using sum_range_sub (fun j => cost μ P (s+j)) L
  rw [tel,sum_add_distrib] at bound
  unfold allowance
  linarith only [bound,cost_start μ P s,boundary_sum s L hb hs]

theorem array_cost (s L T : ℕ) (hb : 0 < b) (hs : h+2*b ≤ s*b)
    (ht : 0 < T) {r c : ℝ}
    (pins : ∀ t ∈ range T, log (Fintype.card (f.Y (s+L) t):ℝ) ≤ c)
    (pay : ∀ j ∈ range L,
      (∑ t ∈ range T, pinnedIncrement μ P f (s+j) t) ≤ T*r) :
    cost μ P (s+L) ≤ L*r + c + allowance (b:=b) (h:=h) s L := by
  refine (initial_cost μ P s L hb hs).trans (add_le_add ?_ le_rfl)
  have bound := sum_le_sum (s:=range T) fun t h =>
    (sum_pinned μ P f s L t).trans (add_le_add le_rfl (pins t h))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_comm,
    sum_const,card_range,nsmul_eq_mul] at bound
  have main := sum_le_sum pay
  rw [sum_const,card_range,nsmul_eq_mul] at main
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ht : 0 < (T:ℝ))
  linarith only [bound,main]

#print axioms array_cost
end Response.ERLower.Macro
