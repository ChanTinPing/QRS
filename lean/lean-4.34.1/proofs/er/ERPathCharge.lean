module

public import ERPathColumns
@[expose] public section

/-! A column budget for two-colour incidences. The history selected
at the parent and the history selected at the child need not be
independent. Only a sum over parent histories is required. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A] [Fintype J]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)

theorem zero_supply {a : A} (hz : supply hd π a = 0)
    (f : ∀ j, Star l A k j → Fin (j.val+1) → ℝ)
    (vanish : ∀ j w b, (w b).tag ≠ a → f j w b = 0) :
    palm hd π (fun j w => ∑ b, f j w b) = 0 := by
  let c (j : Z l) (w : Star l A k j) b := if (w b).tag = a then (1:ℝ) else 0
  have nn (j w b) : 0 ≤ c j w b := by unfold c; split <;> norm_num
  have row (j : Z l) : 0 ≤ avg (π j) (fun w => (∑ b, c j w b) / ((j.val:ℝ)+1)) :=
    Probe.nonneg _ fun _ => div_nonneg (sum_nonneg fun _ _ => nn _ _ _) (by positivity)
  have zero := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ =>
    mul_nonneg ((tag hd l).nonneg j) (row j))).mp hz
  unfold palm avg
  apply sum_eq_zero
  intro j hj
  rcases mul_eq_zero.mp (zero j hj) with h|h
  · exact mul_eq_zero_of_left h _
  refine mul_eq_zero_of_right _ (sum_eq_zero fun w hw => ?_)
  have n0 (w) (_ : w ∈ univ) : 0 ≤ (π j).w w * ((∑ b, c j w b) / ((j.val:ℝ)+1)) :=
    mul_nonneg ((π j).nonneg w) (div_nonneg (sum_nonneg fun b _ => nn j w b) (by positivity))
  rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg n0).mp h w hw) with h0|zeroW
  · exact mul_eq_zero_of_left h0 _
  have none : ∑ b, c j w b = 0 := (div_eq_zero_iff.mp zeroW).resolve_right (by positivity)
  have all (b) : (w b).tag ≠ a := by
    have := (sum_eq_zero_iff_of_nonneg (fun b _ => nn j w b)).mp none b (mem_univ b)
    intro e
    simp [c,e] at this
  have kill (b) := vanish j w b (all b)
  simp only [kill,sum_const_zero,zero_div,mul_zero]

def ColumnBound (μ : J → ℝ) (left : A → ℝ) (C δ : ℝ) :=
  (∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧ (∑ j, t j) ≤ C ∧
    ∀ a, emptyPort rev send a → terminalRead hd π rev a ≤ left a * t (side a)) ∧
  ∀ f : J → ℝ, (∀ j, 0 ≤ f j) → ∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧
    (∑ j, t j) ≤ δ * ∑ j, μ j * f j ∧
    ∀ a, emptyPort rev send a → ∀ x y, x ≠ y →
      pairRead hd π rev side a x y f ≤ left a * t (side a)

theorem side_of_columns {μ : J → ℝ} {left : A → ℝ} {m C δ : ℝ}
    (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (law : Marginals hd π rev send side μ left m) (nd : 0 ≤ δ)
    (bound : ColumnBound hd π rev send side μ left C δ) :
    OneSide hd π rev send side (2*C) (6*k*δ) := by
  constructor
  · obtain ⟨t,nt,low,pay⟩ := bound.1
    refine ⟨chargeRatio μ t,fun j => div_nonneg (nt j) (law.nn j),
      (law.ratio_cost _ _ _ _ _ nt).trans ?_,fun a active =>
        law.pay _ _ _ _ _ active t nt _ (pay _ active) ?_⟩
    · exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
        (sum_nonneg (fun j _ => nt j)) law.range.2).trans low) (by norm_num)
    intro zero
    exact (zero_supply hd π ((sym a).trans zero)
      (fun j w b => if (w b).tag = rev a then (j.val:ℝ) else 0)
      (fun _ _ _ ne => ite_eq_right ne)).le
  intro f nf
  obtain ⟨t,nt,low,pay⟩ := bound.2 f nf
  let g (j : J) := 3*(k:ℝ)*t j
  have ng (j) : 0 ≤ g j := mul_nonneg (by positivity) (nt j)
  refine ⟨chargeRatio μ g,fun j => div_nonneg (ng j) (law.nn j),
    (law.ratio_cost _ _ _ _ _ ng).trans ?_,?_⟩
  · unfold g
    rw [← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (law.bounds _ _ _ _ _ nf).1 (by positivity))
    have h := mul_le_mul_of_nonneg_left low
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (Nat.cast_nonneg k)) law.range.1)
    linarith only [h]
  intro a active x y ne
  refine law.pay _ _ _ _ _ active g ng _ ?_ ?_
  · unfold g
    rw [mul_left_comm (left a)]
    exact mul_le_mul_of_nonneg_left (pay _ active _ _ ne) (by positivity)
  intro zero
  have z := zero_supply hd π ((sym a).trans zero)
    (fun _ w b => pairAt rev side a x y f w b)
    (fun _ _ _ h => by simp [pairAt,h])
  rw [pairRead,z,mul_zero]

#print axioms side_of_columns
end Response.ERLower.Macro
