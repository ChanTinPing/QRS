module

public import ZigzagHighGraphEnvelope
public import ZigzagForcedContactCount
@[expose] public section

/-! Uniform control of the edge-field discrepancy from the overlap
of the two linear label probabilities. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x b : ℕ}

theorem fairEdgeIntensity_bound (z : Label x b → ℝ) {Z : ℝ} {e : Fin x × Fin x}
    (cap : ∀ U, |z U| ≤ Z) (he : e ∈ ER.pairs x) (hb : 2 ≤ b) (hx : b ≤ x) :
    |fairEdgeIntensity z e| ≤ Z*expected x b*((b:ℝ)*(b-1)/((x:ℝ)*(x-1))) := by
  have h : |fairEdgeIntensity z e| ≤ ((labelsAtEdge e b).card:ℝ)*(Z/(2:ℝ)^(b.choose 2)) := by
    unfold fairEdgeIntensity
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (g:=fun _ => Z/(2:ℝ)^(b.choose 2)) (fun U _ => ?_)).trans_eq ?_
    · rw [fairTagged,abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(b.choose 2))]
      exact div_le_div_of_nonneg_right (cap U) (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      rfl
  rw [labelsAtEdge_card e he hb] at h
  refine h.trans_eq ?_
  rw [← incident_choose_ratio hb hx,expected]
  have C : (x.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hx).ne'
  field_simp [C]

theorem highEdgeRemainder_abs_le (R : ER.Edges x) (T : ℝ) (z : Label x b → ℝ)
    (legal : R ⊆ ER.pairs x) {C : ℝ}
    (cap : ∀ e ∈ ER.pairs x, |fairEdgeIntensity z e| ≤ C) :
    |highEdgeRemainder R T z| ≤ (R.card:ℝ)*C+|T| *((ER.pairs x).card:ℝ)*C+((ER.pairs x).card:ℝ)*C^2/2 := by
  let J := fairEdgeIntensity z
  have absR : |∑ e ∈ R, J e| ≤ (R.card:ℝ)*C :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun e he => cap e (legal he))).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  have absE : |∑ e ∈ ER.pairs x, J e| ≤ ((ER.pairs x).card:ℝ)*C :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun e he => cap e he)).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  have sq : ∑ e ∈ ER.pairs x, (J e)^2 ≤ ((ER.pairs x).card:ℝ)*C^2 := by
    refine (sum_le_sum (g:=fun _ => C^2) (fun e he => ?_)).trans_eq (by rw [sum_const,nsmul_eq_mul])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cap e he) _
  have en : 0 ≤ ∑ e ∈ ER.pairs x, (J e)^2 := sum_nonneg fun e _ => sq_nonneg _
  unfold highEdgeRemainder
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add absR ?_)) ?_)
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left absE (abs_nonneg _)
  · rw [abs_of_nonneg (div_nonneg en (by norm_num))]
    exact div_le_div_of_nonneg_right sq (by norm_num)

set_option maxHeartbeats 750000 in
theorem highEdgeRemainder_window {x b : ℕ → ℕ} {a δ ε : ℝ} (h : Peak x b a)
    {C Θ : ℕ → ℝ} (hC : OrderAt x C (-1-δ)) (hΘ : OrderAt x Θ (-1))
    (δp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (x i)) (T : ℝ) (z : Label (x i) (b i) → ℝ),
      R ⊆ ER.pairs (x i) → (R.card:ℝ) ≤ 2*(x i:ℝ)*b i → |T| ≤ Θ i →
      (∀ e ∈ ER.pairs (x i), |fairEdgeIntensity z e| ≤ C i) →
      |highEdgeRemainder R T z| ≤ ε := by
  let X := OrderAt.base h.large
  have r₁ := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul X).mul h.small).mul hC
  have r₂ := (hΘ.mul (X.nat 2)).mul hC
  have r₃ := ((X.nat 2).mul (hC.nat 2)).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  have n₁ : (0:ℝ)+1+0+(-1-δ) < 0 := by linarith
  have n₂ : (-1:ℝ)+(2:ℕ)*1+(-1-δ) < 0 := by norm_num; linarith
  have n₃ : (2:ℕ)*(1:ℝ)+(2:ℕ)*(-1-δ)-0 < 0 := by norm_num; linarith
  have t := ((r₁.add r₂ h.large).add r₃ h.large).zero h.large (max_lt (max_lt n₁ n₂) n₃)
  filter_upwards [hC.pos,hΘ.pos,t.eventually (gt_mem_nhds ep)] with i cp tp e R T z leg size tilt cap
  have N : ((ER.pairs (x i)).card:ℝ) ≤ (x i:ℝ)^2 := by
    have c := card_le_univ (ER.pairs (x i))
    rw [Fintype.card_prod,Fintype.card_fin] at c
    exact_mod_cast (show (ER.pairs (x i)).card ≤ (x i)^2 by simpa only [pow_two] using c)
  refine (highEdgeRemainder_abs_le R T z leg cap).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right size cp.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul tilt N (by positivity) tp.le) cp.le))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right N (sq_nonneg _)) (by norm_num))).trans e.le

end Response.Zigzag.Replica.FibreRepair
