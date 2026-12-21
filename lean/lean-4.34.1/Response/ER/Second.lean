module

public import Response.ER.Window
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k : ℕ}

theorem square_missing (k : ℕ) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) (c : ℝ) :
    2*c*eval us (@singles k) - c^2*Z k us ≤
      eval us (@doubles k) + eval us (@singles k) := by
  have h := @eval_mono k us hu
    (fun s => (2*c)*singles s + (-c^2)*live s)
    (fun s => 1*doubles s + 1*singles s) (by
      intro s
      unfold doubles singles live
      split
      · rename_i he; simp [he]
      · nlinarith [sq_nonneg ((s.card:ℝ)-c)])
  rw [linear,linear] at h
  unfold Z
  linarith

def vOne (k : ℕ) (us : List ℝ) := k * avoiding k 1 us

theorem z_fraction (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    vOne k us / (1+vOne k us) ≤ Z k us := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  obtain ⟨ha,hb,hc⟩ := avoiding_bounds hk us hu
  have hv : 0 < vOne k us := mul_pos hp ha
  have hs := square_missing k us hu (1+vOne k us)
  rw [eval_singles hk,eval_doubles hk] at hs
  have hd : k * ((k:ℝ)-1) * avoiding k 2 us ≤ vOne k us ^ 2 := by
    unfold vOne
    calc
      _ ≤ k * (k:ℝ) * avoiding k 2 us := by gcongr;linarith
      _ ≤ k * (k:ℝ) * (avoiding k 1 us)^2 := by gcongr
      _ = _ := by ring
  change 2*(1+vOne k us)*vOne k us - _ ≤ _ + vOne k us at hs
  have hpos : 0 < 1+vOne k us := by positivity
  apply (div_le_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hs,hd]

theorem log_discount (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    -(1-x)/((k:ℝ)-1) ≤ log (1-(1-x)/k) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : 0 < (k:ℝ)-1 := by linarith
  have h0 : 0 < 1-(1-x)/k := by rw [sub_pos,div_lt_iff₀ hp];linarith
  have ha := log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [log_inv] at ha
  have hb : (1-(1-x)/k)⁻¹ ≤ 1+(1-x)/((k:ℝ)-1) := by
    rw [inv_le_iff_one_le_mul₀ h0]
    field_simp
    nlinarith
  rw [neg_div]
  linarith

theorem log_product_lower (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) :
    log k - (∑ i, (1-(u i).val))/((k:ℝ)-1) ≤ log (vOne k (inputs u)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have ht (i : Fin j) : 0 < 1-(1-(u i).val)/k :=
    lt_of_lt_of_le (base_pos hk) (sub_le_sub_left (div_le_div_of_nonneg_right
      (sub_le_self _ (u i).property.1) hp.le) _)
  simp only [vOne,avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Nat.cast_one,one_mul]
  rw [log_mul hp.ne' (prod_pos (fun i _ => ht i)).ne',log_prod (fun i _ => (ht i).ne'),
    sub_eq_add_neg, Finset.sum_div, ← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  rw [← neg_div]
  exact log_discount hk (u i).property.1 (u i).property.2
end Response.ER
