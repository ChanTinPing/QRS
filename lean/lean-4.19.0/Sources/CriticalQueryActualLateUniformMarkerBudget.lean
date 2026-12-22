module

public import CriticalQueryActualLateCanonicalFullTV
public import CriticalQueryActualLateCountCalendar
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem literal_mask_numerical_bill_monotone (j k m M : ℕ) (hj : j≤k) (hm : m≤M)
    (D B old Λ degreeErr : ℝ) (hD : 0≤D) (hB : 0≤B) (ho : 0≤old)
    (hΛ : 0≤Λ) (he : 0≤degreeErr) :
    literalMaskNumericalBill j m D B old Λ degreeErr≤
      literalMaskNumericalBill k M D B old Λ degreeErr := by
  have hm' : (m:ℝ)≤M := Nat.cast_le.mpr hm
  have jk : (j:ℝ)≤k := Nat.cast_le.mpr hj
  have h1 : (4/D)*((j:ℝ)*Λ)≤(4/D)*((k:ℝ)*Λ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right jk hΛ) (by positivity)
  have h3 : (m:ℝ)^2≤(M:ℝ)^2:=pow_le_pow_left₀ (by positivity) hm' _
  unfold literalMaskNumericalBill
  apply add_le_add
  · apply mul_le_mul hm' _ (by positivity) (by positivity)
    exact add_le_add_left h1 _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)

theorem fixed_raw_host_rate_bill_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (N : ℕ) (ε : ℝ) (he : 0≤ε) :
    0≤FixedRawHostWindow.rateBill G Wh N ε := by
  unfold FixedRawHostWindow.rateBill
  dsimp only
  have hm : 0 ≤ FixedRawHostWindow.mean G := Wh.mean_pos.le
  have hn : 0≤(Fintype.card V:ℝ)-1 := sub_nonneg.mpr Wh.card_gt_one.le
  have hv : 0≤terminalRelativeDegreeVariance G := by
    unfold terminalRelativeDegreeVariance forestUniformMean
    positivity
  positivity

omit [Fintype V] [DecidableEq V] in
theorem bounded_calendar_mask_cap {W : ℕ} (r k cap B J depth radius : ℕ) (a : Path (IntegerAction W) k)
    (hg : boundedCountCalendar k B J a) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hS : 0<(pathLaw (cappedIntegerReference p hp hp1 cap (literalReferenceRemaining r)) [] k).mass a)
    (j : ℕ) (hj : j<k) :
    let c := finiteCountCalendar k a
    let H := finalHistory j [] (chronologicalFixedCounts c j)
    (lateOrdinalSurplusMask r depth radius H (c j)).card≤cap*B := by
  let c := finiteCountCalendar k a
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let P := cappedIntegerReference (W:=W) p hp hp1 cap (literalReferenceRemaining r)
  have hS' : 0<(pathLaw P [] k).mass (chronologicalFixedCounts c k) := by
    rw [count_calendar_recovers]
    exact hS
  have hGood (j : ℕ) (hj : j≤k) : ordinalCountListGood cap (H j) :=
    ordinal_count_list_good_of_script cap j [] (chronologicalFixedCounts c j) True.intro
      (literal_reference_good_full_script r cap p hp hp1 j [] (chronologicalFixedCounts c j)
        (chronological_count_prefix_positive P c k j hj hS'))
  have hAct : ordinalCountActionGood (ordinalFromCounts (H j)) cap (c j) := by
    have hG := hGood (j+1) hj
    have hSnoc (j : ℕ) (past : List (IntegerAction W)) (w : Path (IntegerAction W) j) (next : IntegerAction W) :
        finalHistory (j+1) past (snocMarkPath j w next)=next::finalHistory j past w := by
      induction j generalizing past with
      | zero => rfl
      | succ j ih => exact ih (w.1::past) w.2
    change ordinalCountListGood cap (finalHistory (j+1) []
      (snocMarkPath j (chronologicalFixedCounts c j) (c j))) at hG
    rw [hSnoc] at hG
    exact hG.2
  have hjG := hGood j hj.le
  exact literal_surplus_mask_card_bound r depth radius cap B (H j) (c j)
    (ordinal_count_good_yields_queue_suffix cap _ hjG)
    (literal_layer_width_flat_bound cap B _ hjG (hg.1 j hj.le)) hAct

def canonicalFullMarkerBudget (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (K U J s depth radius : ℕ) (q ε β : ℝ) : ℝ :=
  let D := FixedRawHostWindow.mean G
  let A := Wh.cap*U
  let Λ := frozenLiteralTripleBudget G Wh s
  let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
  (4*(Wh.B:ℝ)/D+q)*((K*Wh.cap*(Wh.cap+2)^radius+Wh.cap*U*J*(Wh.cap+2)^depth:ℕ):ℝ)
    + (K:ℝ)*(literalMaskNumericalBill K A D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ+
      (A:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+4*((U*(s+1):ℕ):ℝ)*β^2+
      (3/2)*((A:ℝ)*q)^2)

theorem canonical_full_marker_budget_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (K U J s depth radius : ℕ) (q ε β : ℝ) (hq : 0≤q) (he : 0≤ε) :
    0≤canonicalFullMarkerBudget G Wh K U J s depth radius q ε β := by
  unfold canonicalFullMarkerBudget literalMaskNumericalBill frozenLiteralTripleBudget oneOrdinalScoreFactor
  dsimp only
  have hm : 0 ≤ FixedRawHostWindow.mean G := Wh.mean_pos.le
  have hr := fixed_raw_host_rate_bill_nonneg G Wh (2*s+1) ε he
  positivity

#print axioms bounded_calendar_mask_cap
#print axioms canonical_full_marker_budget_nonneg
end
end JSP960.CriticalQuery.FixedSample

