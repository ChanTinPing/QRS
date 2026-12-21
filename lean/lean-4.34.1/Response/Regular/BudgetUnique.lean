module

public import Response.Regular.BudgetEntropy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}
variable {t τ u : ℝ} {H J M : B → B → ℝ} {μ : B → ℝ} {rare : B → Bool}

def budgetEstimate (c : Ω → B) (ports : Ω → Fin d → B × B) (ν ρ : Ω → ℝ)
    (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (t : ℝ) : Prop :=
  (∑ a, fiber c ν a * log (budgetLocal c ports ρ M H J μ rare a)) ≤
    (∑ a, cost (fiber c ν a) (fiber c ρ a))/4 + d*t/12*gapEnergy H J

theorem budget_unique (c : Ω → B) {ν ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    (s : PortSupport H J μ) (ht : 0 < t) (hτ : 0 < τ) (hu : 0 < u)
    (small : 4*τ ≤ u) (hm : ∀ a, u ≤ μ a)
    (cap : ∀ a b, J a b ≤ 2) (he : ∀ a, rare a = true → out H a ≤ τ)
    (g : PairBudget H (productTable J (out H)) M t)
    (hz : ∀ a, 0 < budgetNorm M H J μ rare a)
    (law : PortLaw ν ports H) (hp : ∀ ω, 0 ≤ ν ω) (hq : ∀ ω, 0 < ρ ω)
    (ref : ∀ b, 0 < fiber c ρ b)
    (np : ∑ ω, ν ω = 1) (nq : ∑ ω, ρ ω = 1)
    (planted : PortLaw ρ ports (productTable J μ))
    (hd : 0 < (d:ℝ)) {A : ℝ} (ha : 0 ≤ A)
    (edge : (∑ a, cost (out H a) (μ a)) ≤
      544*(∑ b, cost (fiber c ν b) (fiber c ρ b)) + 15000000*gapEnergy H J)
    (mass : massForm J (out H) - 1 ≤ A*(∑ a, cost (out H a) (μ a)))
    (star : budgetEstimate c ports ν ρ M H J μ rare t)
    (smallD : d*(A/2+rarePenalty u τ)*544 ≤ 1/4)
    (smallE : d*(A/2+rarePenalty u τ)*15000000 ≤ d*t/24)
    (feasible : (∑ x, cost (ν x) (ρ x)) ≤
      (d:ℝ)/2 * (∑ a, ∑ b, cost (H a b) (productTable J μ a b))) : ν = ρ := by
  have b := budget_entropy c s ht.le hτ hu small hm cap he g hz law hp hq ref np hd
  have n := table_unit law hd np
  have m := table_unit planted hd nq
  have center (p : Ω → ℝ) (h : ∑ x, p x = 1) : ∑ b, fiber c p b = 1 := by
    simpa using (integrate_fiber c p (fun _ => 1)).symm.trans (by simpa using h)
  rw [← cost_total _ _ (center ν np) (center ρ nq)] at b
  have log_edge :
      (∑ a, ∑ b, cost (H a b) (productTable J μ a b)) =
      ∑ a, ∑ b, H a b * log (H a b / productTable J μ a b) := by
    simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,n,m,sub_add_cancel]
  rw [cost_total _ _ np nq,log_edge] at feasible
  have nn := Finset.sum_nonneg (s:=Finset.univ) fun a _ => cost_nonneg (out_nn s.hx a) (s.mp a)
  have nc := Finset.sum_nonneg (s:=Finset.univ) fun a _ => cost_nonneg
    (show 0 ≤ fiber c ν a from Finset.sum_nonneg fun i _ => by split; exact hp _; exact le_rfl) (ref a)
  have ne : 0 ≤ gapEnergy H J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nw : 0 ≤ A/2+rarePenalty u τ := by
    have l : 0 ≤ log (1+4/τ) := log_nonneg (le_add_of_nonneg_right (by positivity))
    unfold rarePenalty
    positivity
  unfold budgetEstimate at star
  obtain ⟨dz,ez⟩ := absorb_low hd ht nn nc ne (sub_nonneg.mpr feasible) edge mass
    star b nw smallD smallE
  have heq := eq_of_cost (out_nn s.hx) s.mp dz.le
  have hR := eq_of_energy s.hx (product_nn s.hx s.jp) ez
  rw [heq] at hR
  have zero (a b) : H a b * log (H a b / productTable J μ a b) = 0 := by
    rw [hR]
    by_cases z : productTable J μ a b = 0 <;> simp [z]
  simp only [zero,Finset.sum_const_zero,mul_zero] at feasible
  apply eq_of_cost hp hq
  rwa [cost_total _ _ np nq]

end Response.Regular
