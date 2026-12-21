module

public import Response.SATModel.Reassembly
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open Filter

/-- The last digit in the pilot table bounds every remaining order,
including when the table is regarded as a probability measure. -/
theorem deposit_lower (l : Table) (hl : ∀ p ∈ l,p.1 ≤ 377) :
    ∀ᵐ x ∂deposit l, 0.000006 ≤ x.val := by
  induction l with
  | nil => simp [deposit]
  | cons p l ih =>
    have h : (0.000006:ℝ) ≤ (31/32:ℝ)^377 := by
      rw [div_pow,le_div_iff₀ (by positivity),show (0.000006:ℝ) = 3/500000 by norm_num,
        div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
      exact_mod_cast (show 3*32^377 ≤ 31^377*500000 by decide +kernel)
    have hh : (0.000006:ℝ) ≤ (position p.1).val :=
      h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hl p (List.mem_cons_self ..)))
    rw [deposit,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa using hh) _,
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩

theorem pilot_lower : ∀ᵐ x ∂trial.toMeasure, 0.000006 ≤ x.val :=
  Measure.ae_smul_measure (deposit_lower pilot (by decide +kernel)) _

theorem trial_late (j i : ℕ) :
    hit trial (j+i) ≤ hit trial j * (0.999994:ℝ)^i := by
  unfold hit
  rw [←integral_mul_const]
  apply integral_mono_ae (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))
  filter_upwards [pilot_lower] with x hx
  rw [pow_add]
  have hp := sub_nonneg.mpr x.property.2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) i) (pow_nonneg hp _)

theorem weighted_tail {T : Law} (ht : SAT.Regular T ∧ invMoment T ≤ 5) (j n : ℕ) :
    ∑ i ∈ range n, (moment T (j+i)^2-hit trial (j+i))^2 ≤
      5*moment T j^3 + (hit trial j)^2/0.000006 := by
  let r := (0.999994:ℝ)
  have hr : 0 ≤ r := by norm_num [r]
  have hs : r < 1 := by norm_num [r]
  have hX : ∑ i ∈ range n,moment T (j+i) ≤ 5 := by
    have hh := power_budget.mpr ht (j+n)
    rw [sum_range_add] at hh
    exact (le_add_of_nonneg_left (sum_nonneg (fun i _ => (moment_mem T i).1))).trans hh
  have hY := (summable_geometric_of_lt_one hr hs).sum_le_tsum (range n)
    (fun i _ => pow_nonneg hr _)
  rw [tsum_geometric_of_lt_one hr hs] at hY
  have h (i : ℕ) : (moment T (j+i)^2 - hit trial (j+i))^2 ≤
      moment T j ^ 3 * moment T (j+i) + hit trial j ^ 2 * r^i := by
    have h₀ := (moment_mem T (j+i)).1
    have h₁ := (hit_mem trial (j+i)).1
    have hz := trial_late j i
    have hb : hit trial (j+i) ≤ hit trial j :=
      hz.trans (mul_le_of_le_one_right (hit_mem _ _).1 (pow_le_one₀ hr hs.le))
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₀ (moment_down T (Nat.le_add_right _ _)) 3) h₀
    have hq : hit trial (j+i)^2 ≤ hit trial j ^ 2 * r^i := by
      rw [sq,sq,mul_assoc];exact mul_le_mul hb hz h₁ (hit_mem _ _).1
    linarith only [hp,hq,mul_nonneg (sq_nonneg (moment T (j+i))) h₁]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have hx := mul_le_mul_of_nonneg_left hX (pow_nonneg (moment_mem T j).1 3)
  have hy := mul_le_mul_of_nonneg_left hY (sq_nonneg (hit trial j))
  rw [mul_comm 5,show (0.000006:ℝ) = 1-r by norm_num [r],div_eq_mul_inv]
  exact add_le_add hx hy


theorem weighted_all {T : Law} (ht : SAT.Regular T ∧ invMoment T ≤ 5) {j : ℕ}
    (hj : 0 < j) {b : ℝ}
    (hb : ∑ i ∈ range j,(moment T (i+1)^2 - hit trial (i+1))^2 / ((i:ℝ)+1) ≤ b) :
    ‖spectrum (warning T)-spectrum trial‖ ^ 2 ≤
      b+(5*moment T j^3 + (hit trial j)^2/0.000006)/j := by
  let V := spectrum (warning T)-spectrum trial
  let f (n : ℕ) := (moment T (n+1)^2 - hit trial (n+1))^2 / ((n:ℝ)+1)
  have h : HasSum f (‖V‖^2) := by
    rw [←real_inner_self_eq_norm_sq]
    refine (coord_inner _ _).congr_fun (fun i => ?_)
    unfold V f
    rw [coord_sub,warning_coord ht.1,vector_coord ht.1,
      hit_coord trial_alive,← sq]
  apply le_of_tendsto h.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [←Nat.add_sub_of_le hn, sum_range_add]
  refine add_le_add hb ?_
  have hu : ∑ i ∈ range (n-j), (moment T (j+i+1)^2-hit trial (j+i+1))^2 ≤
      5*moment T j ^ 3 + hit trial j ^ 2 / 0.000006 := by
    have ha := weighted_tail ht j ((n-j)+1)
    rw [sum_range_succ'] at ha
    simp only [←add_assoc] at ha
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ha
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ)≤j))
  rw [sum_div]
  apply sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : (0:ℝ)<j)
    (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) i])

#print axioms weighted_all
end Response.SATModel.Field.Mesh
