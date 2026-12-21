module

public import Response.Regular.DotOutsideDraw
public import Response.ER.Operator
@[expose] public section

/-! The actual ER finite query ensemble on a regular-graph socket reservoir.
Only the local query comparison is transported; graph-model semantics are not
part of this module. -/

open Finset Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}

def socketLaw (s : Finset J) (i : J) : ℝ := if i ∈ s then (s.card:ℝ)⁻¹ else 0

theorem socketLaw_action (s : Finset J) (f : J → ℝ) :
    ∑ i, socketLaw s i * f i = (∑ i ∈ s, f i) / (s.card:ℝ) := by
  unfold socketLaw
  simp only [ite_mul,zero_mul,inv_mul_eq_div]
  rw [← sum_filter, ← sum_div]
  simp

omit [Fintype J] [DecidableEq J] in
theorem edge_le_survival (m : ℕ) (E : Ensemble J k) (i j : J) :
    0 ≤ survival m (advance (edgeTrial k i j) E) ∧
    survival m (advance (edgeTrial k i j) E) ≤ survival m E := by
  refine ⟨(survival_mem _ _).1,?_⟩
  obtain ⟨Γ,h,w,S,hw,_,he⟩ := E.rep
  let _ := h
  unfold survival
  rw [edge_run,he]
  apply rpow_le_rpow
  · exact sum_nonneg fun g _ => mul_nonneg (hw g) (survives_mem _).1
  · exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      ((edge_survives (S g) i j).trans (sub_le_self _ (sum_nonneg fun t _ =>
        mul_nonneg (forced_mem _ _ _).1 (forced_mem _ _ _).1))) (hw g)
  · exact (alpha_pos m).le

omit [Fintype J] [DecidableEq J] in
theorem unary_erase_lower (hk : 2 ≤ k) (m : ℕ) (E : Ensemble J k)
    (i : J) (a : UnitInterval) :
    a.val^(alpha m) * survival m E ≤ survival m (advance (unary hk i a) E) := by
  obtain ⟨Γ,h,w,S,hw,_,he⟩ := E.rep
  let _ := h
  have nn : 0 ≤ average w S survives :=
    sum_nonneg fun g _ => mul_nonneg (hw g) (survives_mem _).1
  unfold survival
  rw [unary_run,he,← mul_rpow a.property.1 nn]
  apply rpow_le_rpow (mul_nonneg a.property.1 nn) _ (alpha_pos m).le
  unfold average
  rw [mul_sum]
  apply sum_le_sum
  intro g _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw g)
  unfold mark
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (sub_nonneg.mpr a.property.2) (Nat.cast_nonneg _))
    (sum_nonneg fun j _ => (survives_mem _).1))

def unaryDraw (s : Finset J) (hk : 2 ≤ k) (m : ℕ) (E : Ensemble J k) (a : UnitInterval) : ℝ :=
  (∑ i ∈ s, survival m (advance (unary hk i a) E)) / (s.card:ℝ)

theorem one_socket_test (s : Finset J) (hs : 1 < s.card) (hk : 2 ≤ k)
    (m : ℕ) (E : Ensemble J k) (a : UnitInterval) (ha : 0 < a.val) :
    (distinctDraw s (fun i j => survival m (advance (edgeTrial k i j) E)) +
      survival m (advance (scalarTrial J hk a a) E))/2 ≤
      (1 + 1/(2*a.val^(alpha m)*((s.card:ℝ)-1))) * unaryDraw s hk m E a := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have total : ∑ i, socketLaw s i = 1 := by
    simpa [hc.ne'] using socketLaw_action s (fun _ => (1:ℝ))
  have nonneg (i : J) : 0 ≤ socketLaw s i := by
    unfold socketLaw
    split
    · exact inv_nonneg.mpr hc.le
    · exact le_rfl
  let f (i j : J) := survival m (advance (edgeTrial k i j) E)
  have prod : ∑ i, socketLaw s i * ∑ j, socketLaw s j * f i j = iidDraw s f := by
    simp_rw [socketLaw_action]
    simp only [iidDraw, ← sum_div, div_div, pow_two]
  have iid : (iidDraw s f + survival m (advance (scalarTrial J hk a a) E))/2 ≤
      unaryDraw s hk m E a := by
    have H := one_slot (I:=Unit) hk (p:=socketLaw s) (r:=fun _ => 1)
      (fun _ => a) total (by simp) nonneg m E
    simp only [pairOp,singleOp,Fintype.sum_unique,one_mul] at H
    change ((∑ i, socketLaw s i * ∑ j, socketLaw s j * f i j) +
      survival m (advance (scalarTrial J hk a a) E))/2 ≤ _ at H
    rw [prod,socketLaw_action] at H
    exact H
  apply relative_distinct hs f (rpow_pos_of_pos ha _) (fun i _ j _ =>
    edge_le_survival m E i j) iid
  unfold unaryDraw
  apply (le_div_iff₀ hc).mpr
  calc
    _ = ∑ _i ∈ s, a.val^(alpha m) * survival m E := by
      simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => unary_erase_lower hk m E i a

#print axioms one_socket_test
end Response.Regular.DotOuter
