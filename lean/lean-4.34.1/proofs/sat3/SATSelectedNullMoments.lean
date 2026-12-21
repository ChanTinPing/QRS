module

public import SATPosteriorTriangle
public import SATSelectedHighEnvelope
@[expose] public section

/-! The selected low-end posterior moments from the actual stationary pair. -/

noncomputable section
namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (rate regular)
local notation "P" => SATModel.Boundary.prior
local notation "q" => (0.35758 : ℚ)

private def nullC (n : ℕ) : ℚ := posteriorMajorantCurvature n q
private def nullB (n : ℕ) : ℚ := ((n:ℚ)+2)*q^(n+1)-2*nullC n*q
private def nullA (n : ℕ) : ℚ := q^(n+2)-((n:ℚ)+2)*q^(n+1)*q+nullC n*q^2
private def nullBill (n : ℕ) : ℚ := nullA n+nullB n*0.4291990799+nullC n*0.315
private def nullEnvelope (k : ℕ) : ℚ := 0.2515+0.4972*(0.3576:ℚ)^k

private def nullBoundOK (n : ℕ) : Bool :=
  decide (0 ≤ nullC n ∧ nullB n ≤ 0 ∧ nullBill n ≤ nullEnvelope (n+2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullBoundsChecked : ∀ i : Fin 78, nullBoundOK (i.val+1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullTailChecked : nullBill 78 ≤ 0.2515 := by
  decide +kernel

private theorem nullBoundAt (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 78) :
    0 ≤ nullC n ∧ nullB n ≤ 0 ∧ nullBill n ≤ nullEnvelope (n+2) := by
  have h := nullBoundsChecked ⟨n-1, by omega⟩
  have he : n-1+1 = n := by omega
  change nullBoundOK (n-1+1) = true at h
  rw [he] at h
  exact of_decide_eq_true h

private theorem null_bill_real {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315)
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 78) : mixed ν (n+2) 0 ≤ (nullBill n : ℝ) := by
  let r : ℝ := 0.35758
  let μ := lawMoment P 1
  let M := mixed ν 2 0
  have hC : (nullC n : ℝ) = posteriorMajorantCurvature n r := by
    unfold nullC r
    rw [ratCast_posteriorMajorantCurvature, Rat.cast_ofScientific]
  have hB : (nullB n : ℝ) = ((n:ℝ)+2)*r^(n+1)-2*(nullC n:ℝ)*r := by
    unfold nullB r
    push_cast [Rat.cast_ofScientific]
    rfl
  have hA : (nullA n : ℝ) = r^(n+2)-((n:ℝ)+2)*r^(n+1)*r+(nullC n:ℝ)*r^2 := by
    unfold nullA r
    push_cast [Rat.cast_ofScientific]
    rfl
  have hbill : (nullBill n : ℝ) = (nullA n : ℝ)+(nullB n : ℝ)*0.4291990799+(nullC n : ℝ)*0.315 := by
    unfold nullBill
    push_cast [Rat.cast_ofScientific]
    rfl
  have h := stationaryPosteriorMoment_majorant hcal regular hfix
    (show 0 ≤ r by norm_num [r]) (show r ≤ 1/2 by norm_num [r]) n
  rw [← hC] at h
  have hAB : mixed ν (n+2) 0 ≤ (nullA n : ℝ)+(nullB n : ℝ)*μ+(nullC n : ℝ)*M := by
    rw [hA, hB]
    change _ ≤ _ at h
    linarith only [h]
  obtain ⟨hc, hb, _⟩ := nullBoundAt n hn hn'
  have hc' : (0:ℝ) ≤ (nullC n:ℝ) := by exact_mod_cast hc
  have hb' : (nullB n:ℝ) ≤ 0 := by exact_mod_cast hb
  have hμ := mul_le_mul_of_nonpos_left selected_warning_mean_bounds.1 hb'
  have hM' := mul_le_mul_of_nonneg_left hM hc'
  rw [hbill]
  exact hAB.trans (add_le_add (add_le_add_right hμ _) hM')

/-- The stationary null-end region has a single checked moment envelope
for all orders k≥3. Monotonicity carries the order-80 bound through the
entire unbounded tail. -/
theorem selected_null_posterior_moments {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315)
    {k : ℕ} (hk : 3 ≤ k) : mixed ν k 0 ≤ 0.2515+0.4972*(0.3576:ℝ)^k := by
  by_cases hk' : k ≤ 80
  · let n := k-2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hn' : n ≤ 78 := by dsimp [n]; omega
    have he : n+2=k := by dsimp [n]; omega
    have h := null_bill_real hcal hfix hM n hn hn'
    rw [← he]
    refine h.trans ?_
    have hQ : (nullBill n : ℝ) ≤ (nullEnvelope (n+2) : ℝ) := by
      exact_mod_cast (nullBoundAt n hn hn').2.2
    unfold nullEnvelope at hQ
    push_cast [Rat.cast_ofScientific] at hQ
    exact hQ
  · have h := null_bill_real hcal hfix hM 78 (by norm_num) (by norm_num)
    have htail : (nullBill 78 : ℝ) ≤ 0.2515 := by
      have hQ : (nullBill 78 : ℝ) ≤ ((0.2515 : ℚ) : ℝ) := by exact_mod_cast nullTailChecked
      rwa [Rat.cast_ofScientific] at hQ
    have hk₀ := Shape.mixed_anti ν 0 (show (80:ℕ) ≤ k by omega)
    exact (hk₀.trans (h.trans htail)).trans (le_add_of_nonneg_right (by positivity))

end Response.SATSign
