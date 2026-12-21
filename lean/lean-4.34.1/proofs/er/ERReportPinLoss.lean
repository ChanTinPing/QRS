module

public import ERReportHistory
@[expose] public section

/-! In the common physical transcript coupling, only queries addressed to
removed slots are lost. Replies are immaterial to this loss count. -/

open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {W X : Type} [Fintype W] [Fintype X]

private def indicator (r : Prop) : ℝ := if r then 1 else 0

omit [Fintype W] in
theorem pin_oneAddress (μ : Probe.Law X) (x : X → Query W) (t : ℕ) (w : W) (j : Fin t)
    (f : X → ℝ) :
    avg (pins μ x t w) (fun a => f (a j).1) = avg μ f := by
  unfold pins
  rw [Probe.refresh (ask μ x w) j]
  simp only [Function.update_self, avg_const]
  rw [ask, avg_joint]
  simp only [avg_const]

omit [Fintype W] in
theorem pin_address_loss (μ : Probe.Law X) (x : X → Query W) (t : ℕ) (w : W)
    (removed : X → Prop) :
    avg (pins μ x t w) (fun a => indicator (∃ j, removed (a j).1)) ≤
      (t : ℝ) * avg μ (fun r => indicator (removed r)) := by
  have h (a : Fin t → X × Bool) :
      (indicator (∃ j, removed (a j).1)) ≤
        ∑ j, indicator (removed (a j).1) := by
    unfold indicator
    split <;> rename_i ht
    · obtain ⟨j, hj⟩ := ht
      exact (show (1 : ℝ) = indicator (removed (a j).1) by simp [indicator,hj]).le.trans
        (single_le_sum (f := fun i => indicator (removed (a i).1))
          (fun i _ => by unfold indicator; split <;> norm_num) (mem_univ j))
    · exact sum_nonneg (fun i _ => by split <;> norm_num)
  refine (Probe.mono (pins μ x t w) h).trans_eq ?_
  rw [Probe.avg_sum]
  have h1 (j : Fin t) :
      avg (pins μ x t w) (fun a => indicator (removed (a j).1)) =
        avg μ (fun r => indicator (removed r)) :=
    pin_oneAddress μ x t w j (fun r : X => indicator (removed r))
  rw [sum_congr rfl (fun j _ => h1 j)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

theorem uniform_slot_mass (R : Finset S) :
    avg (uniform (S × A)) (fun z => indicator (z.1 ∈ R)) =
      (R.card : ℝ) / Fintype.card S := by
  have he : uniform (S × A) = Response.SATGraph.joint (uniform S) (fun _ => uniform A) := by
    apply law_weights
    intro z
    simp [uniform, Response.SATGraph.joint, Fintype.card_prod, mul_comm]
  rw [he, avg_joint]
  have h (s : S) : avg (uniform A) (fun _ => indicator (s ∈ R)) =
      (indicator (s ∈ R)) := avg_const _ _
  rw [show (fun s : S => avg (uniform A) (fun _ => indicator (s ∈ R))) =
    (fun s : S => indicator (s ∈ R)) from funext h]
  change (∑ s : S, (Fintype.card S : ℝ)⁻¹ * (indicator (s ∈ R))) = _
  rw [← mul_sum]
  have zz : (∑ s : S, indicator (s ∈ R)) = R.card := by
    calc
      _ = ∑ s ∈ R, indicator (s ∈ R) := (sum_subset (subset_univ R)
        (fun s _ hs => by simp [indicator,hs])).symm
      _ = ∑ _s ∈ R, (1 : ℝ) := sum_congr rfl (fun s hs => by simp [indicator,hs])
      _ = _ := by simp
  exact (congrArg (fun x : ℝ => (Fintype.card S : ℝ)⁻¹ * x) zz).trans (by ring)

theorem uniform_slot_mass_if (R : Finset S) :
    avg (uniform (S × A)) (fun z => if z.1 ∈ R then (1:ℝ) else 0) =
      (R.card : ℝ) / Fintype.card S := by
  rw [← uniform_slot_mass (A := A) R]
  apply congrArg (avg (uniform (S × A)))
  funext z
  by_cases hz : z.1 ∈ R <;> simp [indicator, hz]

omit [Fintype W] in
/-- For any fixed actual word, even after conditioning on it, a removed
physical socket can only affect the transcript when its address is hit. -/
theorem physical_pin_loss (x : S × A → Query W) (t : ℕ) (w : W) (R : Finset S) :
    avg (pins (uniform (S × A)) x t w) (fun a => indicator (∃ j, (a j).1.1 ∈ R)) ≤
      (t : ℝ) * R.card / Fintype.card S := by
  have h := pin_address_loss (uniform (S × A)) x t w (fun z => z.1 ∈ R)
  have he := uniform_slot_mass (A := A) R
  exact h.trans_eq (by rw [he, ← mul_div_assoc])

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.physical_pin_loss
