module

public import ERRequestCost
@[expose] public section

/-! No iid concentration hypothesis remains in the marked pool bound. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (κ : ∀ l, Z l → Probe.Law (Tape l (C l) k)) (μ : ∀ l, Probe.Law (C l))
    (rev : ∀ l, C l → C l) (H : ℕ → ℕ → ℕ)

def shuffles (d : ℝ) (l i : ℕ) := requestLaw (m:=M d l i) (H l i) (rev l)

private theorem double_budget {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]
    (p : Probe.Law X) (r : X → Probe.Law Y) (f : X → Y → ℝ)
    (g : S → X → Y → ℝ) (u : S → ℝ) (a b : ℝ)
    (pay : ∀ x y, a * f x y ≤ ∑ s, g s x y)
    (cost : ∀ s, avg p (fun x => avg (r x) (g s x)) ≤ b * u s) :
    a * avg p (fun x => avg (r x) (f x)) ≤ b * ∑ s, u s := by
  simp only [← Probe.scale]
  refine (Probe.mono p (fun x => Probe.mono (r x) (pay x))).trans ?_
  simp only [avg_finset_sum',mul_sum]
  exact sum_le_sum fun s _ => cost s

theorem shortage_bound (l i : ℕ) (hr : Function.Involutive (rev l))
    (hb : balanced hd (κ l) (rev l) (μ l)) (hm : H l i ≤ M d l i) :
    (H l i:ℝ) * errorProb κ (requests μ H d) (shuffles rev H d) hd H rev l i ≤
      √(M d l i:ℝ) * ∑ s, fluctuation hd (κ l) (rev l) (μ l) s := by
  exact double_budget (tensor (q hd l i)) (draws (κ l) (requests μ H d l i))
    (fun _ p => if feasible (H l i) (rev l) (tapeTag p.1)
      (requestLaw (H l i) (rev l) (tapeTag p.1) p.2) then 0 else 1)
    (fun s z p => debit (rev l) (μ l) (H l i) s z p.1 p.2)
    (fluctuation hd (κ l) (rev l) (μ l)) _ _
    (fun z p => bad_charge (rev l) (μ l) (H l i) hr hm z p.1 p.2)
    (fun s => debit_avg hd (κ l) (rev l) (μ l) hb s i (H l i))

def Cushion (d : ℝ) :=
  ∀ᶠ l in atTop, (∀ᶠ i in atTop, 0 < H l i ∧ H l i ≤ M d l i) ∧
    Tendsto (fun i => √(M d l i:ℝ) / H l i) atTop (𝓝 0)

theorem rare (hr : ∀ l, Function.Involutive (rev l))
    (hb : ∀ᶠ l in atTop, balanced hd (κ l) (rev l) (μ l)) (hc : Cushion H d) :
    RareFailure κ (requests μ H d) (shuffles rev H d) hd H rev := by
  filter_upwards [hb,hc] with l bal c
  have up := c.2.mul_const (∑ s, fluctuation hd (κ l) (rev l) (μ l) s)
  rw [zero_mul] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · exact Eventually.of_forall fun i => Probe.nonneg _ (fun z =>
      Probe.nonneg _ (fun p => by split <;> norm_num))
  filter_upwards [c.1] with i hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hi.1),mul_comm]
  exact shortage_bound hd κ μ rev H l i (hr l) bal hi.2

#print axioms rare
end Response.ERLower.Macro
