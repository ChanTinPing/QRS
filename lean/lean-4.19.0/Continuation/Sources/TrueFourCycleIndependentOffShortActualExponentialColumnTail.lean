module

public import TrueFourCycleIndependentOffShortPositiveColumnLimit
public import TrueFourCycleIndependentOffShortActualBackCardAtOriginalRoot
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival NormedSpace
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Topology
noncomputable section

/-- The genuine physical exponent, evaluated at one pivot and all
original roots, has a factorial tail. The time input is S-u, not
a second independently sampled clock. -/
theorem off_short_actual_exponential_column_tail
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h S ζ u : ℝ) (J : ℕ) (f : CutEdge G)
    (hh : 1≤h) (hζ : 0≤ζ) (hu₀ : 0≤u) (huS : u≤S) (hSmall : ζ*S≤1)
    (hClock : 2*S=Real.log (1+2*h))
    (hRow : ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
      then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let P := physicalTransition G T hw h
    ∑ e : CutEdge G, |(exp ℝ ((-(S-u)) • P)) (Pi.single f 1) e -
      (∑ k∈range J, ((-(S-u))^k/(k.factorial:ℝ))*(P^k) (Pi.single f 1) e)| ≤
      (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2 := by
  intro P
  let B := offShortTrueIncidenceMatrix G T hw h
  let w : ℝ := 2*(1+ζ)
  let x : ℝ := S*w
  let v : CutEdge G→ℝ := Pi.single f 1
  let Z := (-(S-u)) • P
  have hh' : 0<h := by linarith
  have hS : 0≤S := hu₀.trans huS
  have hw₀ : 0≤w := by unfold w; positivity
  have hx : 0≤x := mul_nonneg hS hw₀
  have hB : ∀ k e j,0≤(B^k) e j := by
    intro k
    induction k with
    | zero => intro e j; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro e j
      rw [pow_succ,Matrix.mul_apply]
      apply Finset.sum_nonneg
      intro t _
      apply mul_nonneg (ih _ _)
      unfold B offShortTrueIncidenceMatrix
      positivity
  let A (k : ℕ) (e : CutEdge G) := ((-(S-u))^k/(k.factorial:ℝ))*(P^k) v e
  let E (e : CutEdge G) := (exp ℝ Z) v e
  have hLim (e : CutEdge G) : Tendsto (fun n : ℕ=>∑ k∈range n,A k e) atTop (𝓝 (E e)) := by
    have hLim := off_fresh_signed_trunk_power_series P (S-u) v e
    apply hLim.congr'
    filter_upwards with n
    apply Finset.sum_congr rfl
    intro k _
    unfold A
    rw [div_eq_mul_inv, mul_comm ((-(S-u))^k)]
  have hCols (k : ℕ) : (∑ e : CutEdge G, |A k e|)≤x^k/(k.factorial:ℝ) := by
    have hMaj := off_short_true_backward_row_majorant G T hw h w hh' hw₀ hRow k f
    have hPow (e : CutEdge G) : (P^k) v e=(B^k) e f :=
      off_short_actual_operator_as_incidence_power G T hw h f k e
    simp only [A,hPow,abs_mul,abs_of_nonneg (hB k _ _),abs_div,abs_pow,
      abs_neg,abs_of_nonneg (sub_nonneg.mpr huS),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial),←Finset.mul_sum]
    unfold B
    rw [off_short_true_incidence_power_fixed_pivot G T hw h]
    rw [←off_short_true_incidence_row_as_walk] at hMaj
    calc
      _ ≤ (S^k/(k.factorial:ℝ))*w^k := by
        refine mul_le_mul ?_ hMaj ?_ ?_
        · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr huS) (by linarith) _) (by positivity)
        · exact Finset.sum_nonneg (fun e _=>hB k f e)
        · positivity
      _ = _ := by unfold x; rw [mul_pow S w k]; ring
  refine (off_short_positive_column_limit A E J x hx hLim hCols).trans ?_
  have hE : Real.exp (2*x) ≤ (9*Real.exp 4)*h^2 := by
    have hX : 2*x=2*S+2*S+4*(ζ*S) := by unfold x w; ring
    rw [hX,Real.exp_add,Real.exp_add,hClock,Real.exp_log (by linarith)]
    have hin : (1+2*h)^2≤(3*h)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hex := Real.exp_le_exp.mpr (show 4*(ζ*S)≤4 by linarith)
    calc
      _ = (1+2*h)^2*Real.exp (4*(ζ*S)) := by ring
      _ ≤ (3*h)^2*Real.exp 4 := mul_le_mul hin hex (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring)

end
end JSP960.TrueFourCycle
