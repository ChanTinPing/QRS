module

public import SATMidScalar
public import SATMidEnergy
public import SATNullSchurNodeLink
@[expose] public section

/-! Full countwise spectral comparison from the two selected node lists. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT Set
open SATModel.Boundary (rate rate_pos)
open scoped RealInnerProductSpace
local notation "P" => SATModel.Boundary.prior

def Prices₂ : Prop := ∀ row ∈ nullSchurNodeRows2, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
  nullSchurChartRead false row.q s x ≤ row.chartPrice s x

def Prices₃ : Prop := ∀ row ∈ nullSchurNodeRows3, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
  nullSchurChartRead true row.q s x ≤ row.chartPrice s x

theorem test₂_of_prices (h : Prices₂) : Test₂ :=
  fun _ hp => nullSchurTwo_scalar_of_chart_prices h hp

theorem test₃_of_prices (h : Prices₃) : Test₃ := by
  have he : nullSchurNodeRows3.map (fun row => 1000000-row.yUnits) =
      nullSchurThreeNodes := by decide +kernel
  have hd : ∀ row ∈ nullSchurNodeRows3, row.yUnits ≤ 1000000 ∧ row.boundUnits = 2700000 := by
    decide +kernel
  intro q hq
  apply nullSchurThreeResponse_le_of_nodes _ hq
  intro n hn
  rw [← he] at hn
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hn
  obtain ⟨hy,hB⟩ := hd row hr
  have hy' : (row.yUnits:ℝ) ≤ 10^6 := by exact_mod_cast hy
  have hq' : row.q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy'),sub_le_self _ (by positivity)⟩
  have hb := nullSchurNode_response_of_chart row true (Or.inr hr) hq' (h row hr)
  change nullSchurThreeResponse row.q ≤ _ at hb
  rw [hB] at hb
  have he' : ((1000000-row.yUnits:ℕ):ℝ)/10^6 = row.q := by
    unfold SchurNullNodeRow.q
    rw [Nat.cast_sub hy]
    norm_num
    ring
  rw [he']
  linarith only [hb]

theorem split_energy (a : Test₂) (b : Test₃) {z w : Space} (hz : z ∈ central) (hw : w ∈ off) :
    gain * ⟪z+w,operator (z+w)⟫ ≤ ‖plan₂.undo.act z‖^2 + ‖plan₃.undo.act w‖^2 := by
  have h₁ := (off.mem_orthogonal' z).mp hz _ (operator_off hw)
  have h₂ : ⟪w,operator z⟫ = 0 :=
    (show ⟪operator w,z⟫ = ⟪w,operator z⟫ from operator_symm.isSymmetric _ _).symm.trans
      ((off.mem_orthogonal z).mp hz _ (operator_off hw))
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h₁,h₂,add_zero,zero_add,mul_add]
  exact add_le_add ((schur₂ a).diagonal_estimate hz) ((schur₃ b).complement_estimate hw)

variable {ν : ChannelLaw}

/-- The comparison is valid for every calibrated law. The variance cap
only enters the separate estimate of the real penalty. -/
theorem cost_bound (a : Test₂) (b : Test₃) (hcal : Calibrated P ν) :
    Reflection.costPair rate (End.blind P) ν ≤
      rate * 0.9999 * (∑' k, nullCountEnergy ν (k+2)) := by
  let w := off.starProjection (input hcal)
  let z := input hcal - w
  have hz : z ∈ central := off.sub_starProjection_mem_orthogonal _
  have hw : w ∈ off := off.starProjection_apply_mem _
  have he : input hcal = z+w := (sub_add_cancel _ _).symm
  have hr : 2*rate ≤ 12.80036 := by
    have hh := SATModel.Boundary.rate_mem.2
    change rate ≤ SATModel.Field.hi at hh
    norm_num [SATModel.Field.hi,SATModel.Field.upper] at hh
    linarith only [hh]
  have hR := rate_pos
  have hg : 0 < gain := gain_pos
  have hq : 2*rate^2/gain ≤ rate*0.9999 := by
    rw [div_le_iff₀ hg,gain]
    linarith only [mul_le_mul_of_nonneg_left hr hR.le]
  rw [cost_identity hcal,he]
  calc
    _ = 2*rate^2/gain * (gain * ⟪z+w,operator (z+w)⟫) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (split_energy a b hz hw) (by positivity)
    _ ≤ _ := mul_le_mul hq (count_total hcal hz hw he) (by positivity) (by positivity)

theorem cost_of_prices (a : Prices₂) (b : Prices₃) (hcal : Calibrated P ν) :
    Reflection.costPair rate (End.blind P) ν ≤
      rate * 0.9999 * (∑' k, nullCountEnergy ν (k+2)) :=
  cost_bound (test₂_of_prices a) (test₃_of_prices b) hcal

/-- Only the two explicitly enumerated bivariate chart certificates are
needed to finish the low range at the selected prior and rate. -/
theorem low_score (a : Prices₂) (b : Prices₃) (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315) :
    score rate ν ≤ 0 := by
  by_cases he : ν = End.blind P
  · rw [he,End.blind_zero]
  exact (selected_null_score_of_count_energy_bound hcal hfix hM he
    (ρ := 0.9999) (by norm_num) (by norm_num) (cost_of_prices a b hcal)).le

end Response.SATSign.Middle
