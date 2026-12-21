module

public import Response.Regular.PivotSandwich
@[expose] public section

open Real Finset Filter Topology
noncomputable section
namespace Response.Regular.Pivot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n N : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem project_law (u : X → ℝ) (U : A → A → ℝ) (law : PortLaw u f U) (a : A × A) :
    project f u a = U a.1 a.2 := by
  rw [project,table_entry law,mul_div_cancel_left₀ _ (by positivity)]

omit [Fintype A] in
theorem project_mono {u v : X → ℝ} (h : ∀ x, u x ≤ v x) (a : A × A) :
    project f u a ≤ project f v a := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h x) (site_count_nonneg _ _ _)

omit [Fintype A] in
theorem project_mul (u : X → ℝ) (c : ℝ) (a : A × A) :
    project f (fun x => c * u x) a = c * project f u a := by
  simp only [project,mul_assoc,← mul_sum,mul_div_assoc]

omit [Fintype A] in
theorem project_sub (u v : X → ℝ) (a : A × A) :
    project f (fun x => u x - v x) a = project f u a - project f v a := by
  simp only [project,sub_mul,sum_sub_distrib,sub_div]

include g

theorem exposure_project (t : X → ℕ) (N : ℕ) (a : A × A) :
    project f (freq N t) a = exposure f N t a :=
  project_law _ _ (tally f t N g.hd) a

theorem fluctuation (t : X → ℕ) (N : ℕ) :
    project f (fluct N (freq N t) p) =
      fluct N (exposure f N t) (Function.uncurry H) := by
  funext a
  unfold fluct
  rw [project_mul,project_sub,exposure_project g,project_law _ _ g.law]
  rfl

theorem relative_ports (t : X → ℕ) {ρ : ℝ}
    (lo : ∀ x, (1-ρ)*p x ≤ freq N t x) (hi : ∀ x, freq N t x ≤ (1+ρ)*p x)
    (a : A × A) :
    (1-ρ)*H a.1 a.2 ≤ exposure f N t a ∧ exposure f N t a ≤ (1+ρ)*H a.1 a.2 := by
  have b := project_mono (f:=f) lo a
  have c := project_mono (f:=f) hi a
  rw [project_mul,project_law _ _ g.law,exposure_project g] at b c
  exact ⟨b,c⟩

end Response.Regular.Pivot
