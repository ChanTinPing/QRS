module

public import Response.Regular.RowError
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H J : Labels C → Labels C → ℝ} {p : ℝ}

theorem centre_energy (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ))
    (jp : ∀ a b, 0 ≤ J a b) (cap : ∀ a b, J a b ≤ 2)
    (n : ∑ x, ν x = 1)
    (ref : ∀ b : Labels C, 0 < fiber (centres (d:=d)) (pairedLaw p) b) :
    let r := fiber centres ν
    let μ := fiber (centres (d:=d)) (pairedLaw p)
    (∑ a, r a * rowError H J a) ≤ 2*gapEnergy H J ∧
    (∑ a, (μ a + r a) * rowError H J a) ≤
      6*gapEnergy H J + 6*∑ a, cost (r a) (μ a) := by
  intro r μ
  have v : 0 < ((d+1:ℕ):ℝ) := by positivity
  have e := table_pos law v pos
  have h := row_error_bound e jp cap (table_unit law v n)
  have c := centre_below_port law pos hd
  have rn (a) : 0 ≤ r a := Finset.sum_nonneg fun _ _ => by split; exact pos _; exact le_rfl
  rw [← energy_rows e]
  exact ⟨weighted_actual c (fun a => (h a).1),
    weighted_reference c rn ref (fun a => (h a).1) (fun a => (h a).2)⟩

end Response.Regular
