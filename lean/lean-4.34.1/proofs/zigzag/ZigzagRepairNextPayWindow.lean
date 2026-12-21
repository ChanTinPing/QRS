module

public import ZigzagRepairNextPayRates
public import ZigzagRepairNextPayOne
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

/-- Uniform weighted price of the first hit and of a second hit without
a whole top class. No assumption that U lies in V is needed. -/
theorem charged_window {u b : ℕ → ℕ} (h : Peak u b (4/3)) :
    ∀ᶠ i in atTop, ∀ (V U : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
      P ∈ parts V (b i) k → 949*u i ≤ 1000*V.card → U.card = b i →
      (∑ σ ∈ (univ.filter fun σ : Equiv.Perm V => 1 ≤ internalCount U P σ),
        (2:ℝ)^internalCount U P σ) ≤ V.card.factorial * (u i:ℝ)^(-(0.9:ℝ)) ∧
      (∑ σ ∈ (univ.filter fun σ : Equiv.Perm V => 2 ≤ internalCount U P σ ∧
          ∀ D ∈ rename σ.symm P, (D ∩ U).card < b i-1),
        (2:ℝ)^internalCount U P σ) ≤ V.card.factorial * (u i:ℝ)^(-(1.7:ℝ)) := by
  have base := OrderAt.base h.large
  have Z := base.power 0.88
  have large := (OrderAt.fixed h.large zero_lt_one).smaller Z h.large (by norm_num)
  have lim := (OrderAt.fixed h.large (exp_pos 1)).smaller
    ((Z.nat 2).mul (base.power (-1.7))) h.large (by norm_num)
  filter_upwards [contact_window h,weighted_window h,large,lim,
    h.big.eventually (eventually_ge_atTop (4:ℝ))] with i first second hz hl hb V U P k hp hv hu
  obtain ⟨lt,bnd⟩ := second V hv
  refine ⟨first V U P k hp hv hu lt,?_⟩
  let z := (u i:ℝ)^(0.88:ℝ)
  have hZ : 1 < z := hz
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  refine (paid_two (by rwa [hu] : U.card < V.card) hp (by exact_mod_cast hb) hu hZ.le _
    (fun _ hc => (mem_filter.mp hc).2)).trans ?_
  rw [mul_left_comm (z^2)]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr bnd).trans hl.le) (by positivity)

#print axioms charged_window


end Response.Zigzag.Replica.FibreRepair
