module

public import SATNullSchurNodePrices
public import SATNullSchurTwoEndpoint
@[expose] public section

/-! Match the square coordinates of the polynomial node tests to the
actual selected two-list prior. -/

noncomputable section
namespace Response.SATSign
open Response.ER (UnitInterval)
open Response.SAT Set Finset MeasureTheory Filter

def nullSchurChartArmA (s x : ℝ) : ℝ := s*(1-x)/(1+x-s*x)
def nullSchurChartArmB (x : ℝ) : ℝ := 1-x
def nullSchurChartU (s x : ℝ) : ℝ := (1+x-s)/(1+x)
def nullSchurChartV (s x : ℝ) : ℝ := s*x/(1+x)

/-- Every sorted pair of strictly positive survival arms is represented
by a point of the square used in the proper Schur-node certificates. -/
theorem nullSchurChart_decode (a b : UnitInterval) (ha : 0<a.val) (hab : a.val≤b.val) :
    ∃ s x : ℝ, s∈Icc (0:ℝ) 1 ∧ x∈Icc (0:ℝ) 1 ∧
      a.val=nullSchurChartArmA s x ∧ b.val=nullSchurChartArmB x ∧
      (report a b).val=nullSchurChartU s x ∧ (report b a).val=nullSchurChartV s x := by
  let A := a.val
  let B := b.val
  let U := (report a b).val
  let V := (report b a).val
  let x := 1-B
  let s := 1-U+V
  have hA : 0<A := ha
  have hB : B∈Icc (0:ℝ) 1 := b.property
  have hW : 0<W A B := by
    rw [balance]
    exact add_pos_of_pos_of_nonneg hA (mul_nonneg (sub_nonneg.mpr a.property.2) hB.1)
  have hW' : W B A=W A B := by unfold W; ring
  have hU : U=(1-A)*B/W A B := rfl
  have hV : V=(1-B)*A/W A B := by
    change update B A=_
    unfold update force
    rw [hW']
  have hUV : V≤U := by
    rw [hU,hV]
    exact (div_le_div_iff_of_pos_right hW).mpr (by linarith only [show A≤B from hab])
  have hx : x∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hB.2,sub_le_self _ hB.1⟩
  have hs : s∈Icc (0:ℝ) 1 := ⟨add_nonneg (sub_nonneg.mpr (report a b).property.2)
    (report b a).property.1,by unfold s; linarith only [hUV]⟩
  have hM : 0<1+x := by linarith only [hx.1]
  have hL : 0<1+x-s*x := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hs.2)]
  have hS : s=A*(1+x)/W A B := by
    unfold s
    rw [hU,hV]
    field_simp [hW.ne']
    unfold x W
    ring
  refine ⟨s,x,hs,hx,?_,?_,?_,?_⟩
  · apply (eq_div_iff hL.ne').mpr
    rw [hS]
    field_simp [hW.ne']
    unfold x W
    ring
  · unfold nullSchurChartArmB x
    ring
  · apply (eq_div_iff hM.ne').mpr
    change U*(1+x)=1+x-s
    rw [hS,hU]
    field_simp [hW.ne']
    unfold W
    ring
  · apply (eq_div_iff hM.ne').mpr
    change V*(1+x)=s*x
    rw [hS,hV]
    unfold x
    ring

def nullSchurChartBasis (basis : SchurNullBasis) (s x : ℝ) : ℝ :=
  match basis with
  | .output k => ((nullSchurChartU s x)^k.val+(nullSchurChartV s x)^k.val)/2
  | .arm i j => ((nullSchurChartArmA s x)^i.val*(nullSchurChartArmB x)^j.val+
      (nullSchurChartArmA s x)^j.val*(nullSchurChartArmB x)^i.val)/2

def SchurNullNodeRow.chartPrice (row : SchurNullNodeRow) (s x : ℝ) : ℝ :=
  (∑ k∈range 27, (row.coeffUnits.getD k 0:ℝ)*nullSchurChartBasis (nullSchurNodeBasis k) s x)/10^12

def SchurNullNodeRow.q (row : SchurNullNodeRow) : ℝ := 1-(row.yUnits:ℝ)/10^6

def nullSchurRead (three : Bool) (q U V : ℝ) : ℝ :=
  if three then nullSchurThreeRead q U V else nullSchurTwoRead q U V

def nullSchurSymRead (three : Bool) (q U V : ℝ) : ℝ :=
  (nullSchurRead three q U V+nullSchurRead three q V U)/2

def nullSchurChartRead (three : Bool) (q s x : ℝ) : ℝ :=
  nullSchurSymRead three q (nullSchurChartU s x) (nullSchurChartV s x)

private theorem nullSchurBasisRead_swap (basis : SchurNullBasis) (p : Input) :
    nullSchurBasisRead basis p.swap=nullSchurBasisRead basis p := by
  cases basis <;> simp only [Prod.swap,nullSchurBasisRead,nullPriorValues,nullOrientation] <;> ring

private theorem rowPrice_swap (row : SchurNullNodeRow) (p : Input) :
    row.price p.swap=row.price p := by
  simp only [SchurNullNodeRow.price,nullSchurBasisRead_swap]

private theorem chart_le_sorted (row : SchurNullNodeRow) (three : Bool)
    (hC : ∀ s∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) 1, nullSchurChartRead three row.q s x≤row.chartPrice s x)
    (p : Input) (hp : 0<p.1.val) (hp' : p.1.val≤p.2.val) :
    nullSchurSymRead three row.q (nullPriorValues p).1 (nullPriorValues p).2≤row.price p := by
  obtain ⟨s,x,hs,hx,hA,hB,hU,hV⟩ := nullSchurChart_decode p.1 p.2 hp hp'
  have hBasis (basis : SchurNullBasis) : nullSchurChartBasis basis s x=nullSchurBasisRead basis p := by
    cases basis
    · simp only [nullSchurChartBasis,nullSchurBasisRead,nullPriorValues,nullOrientation,hU,hV]
    · simp only [nullSchurChartBasis,nullSchurBasisRead,hA,hB]
  have hChart := hC s hs x hx
  unfold nullSchurChartRead SchurNullNodeRow.chartPrice at hChart
  simp_rw [hBasis] at hChart
  change nullSchurSymRead three row.q (report p.1 p.2).val (report p.2 p.1).val≤_
  rwa [hU,hV]

theorem nullSchurChart_le (row : SchurNullNodeRow) (three : Bool)
    (hC : ∀ s∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) 1, nullSchurChartRead three row.q s x≤row.chartPrice s x)
    (p : Input) (hp : 0<p.1.val) (hp' : 0<p.2.val) :
    nullSchurSymRead three row.q (nullPriorValues p).1 (nullPriorValues p).2≤row.price p := by
  by_cases h : p.1.val≤p.2.val
  · exact chart_le_sorted row three hC p hp h
  · have hh := chart_le_sorted row three hC p.swap hp' (le_of_not_ge h)
    rw [rowPrice_swap] at hh
    unfold nullSchurSymRead at hh ⊢
    simpa only [Prod.swap,nullPriorValues,nullOrientation,add_comm] using hh

def nullSchurActualResponse (three : Bool) (q : ℝ) : ℝ :=
  if three then nullSchurThreeResponse q else nullSchurTwoResponse q

private theorem symRead_eq (three : Bool) {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    (∫ p : Input, nullSchurSymRead three q (nullPriorValues p).1 (nullPriorValues p).2 ∂nullPriorArms) =
      nullSchurActualResponse three q := by
  let F (p : Input) := nullSchurRead three q (nullPriorValues p).1 (nullPriorValues p).2
  have hF : Integrable F nullPriorArms := by
    cases three
    · exact nullSchurTwoRead_integrable hq
    · exact nullSchurThreeRead_integrable hq
  have hS : MeasurePreserving Prod.swap nullPriorArms nullPriorArms := Measure.measurePreserving_swap
  have hFM : Integrable F (nullPriorArms.map Prod.swap) := by rwa [hS.map_eq]
  have hFS : Integrable (fun p=>F p.swap) nullPriorArms :=
    (integrable_map_measure hFM.aestronglyMeasurable hS.measurable.aemeasurable).mp hFM
  have he : (∫ p, F p.swap ∂nullPriorArms)=(∫ p, F p ∂nullPriorArms) := by
    rw [← integral_map hS.measurable.aemeasurable hFM.aestronglyMeasurable,hS.map_eq]
  change (∫ p, (F p+F p.swap)/2 ∂nullPriorArms)=_
  rw [integral_div,integral_add hF hFS,he,← two_mul,mul_div_cancel_left₀ _ (by norm_num)]
  cases three <;> rfl

/-- A comparison on the polynomial test square gives the genuine
selected-node bound, through the checked signed expectation budget. -/
theorem nullSchurNode_response_of_chart (row : SchurNullNodeRow) (three : Bool)
    (hRow : row∈nullSchurNodeRows2 ∨ row∈nullSchurNodeRows3) (hq : row.q∈Icc (0:ℝ) 1)
    (hC : ∀ s∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) 1, nullSchurChartRead three row.q s x≤row.chartPrice s x) :
    nullSchurActualResponse three row.q≤(row.boundUnits:ℝ)/10^7 := by
  let F (p : Input) := nullSchurRead three row.q (nullPriorValues p).1 (nullPriorValues p).2
  have hF : Integrable F nullPriorArms := by
    cases three
    · exact nullSchurTwoRead_integrable hq
    · exact nullSchurThreeRead_integrable hq
  have hS : MeasurePreserving Prod.swap nullPriorArms nullPriorArms := Measure.measurePreserving_swap
  have hFM : Integrable F (nullPriorArms.map Prod.swap) := by rwa [hS.map_eq]
  have hFS : Integrable (fun p=>F p.swap) nullPriorArms :=
    (integrable_map_measure hFM.aestronglyMeasurable hS.measurable.aemeasurable).mp hFM
  have hSym : Integrable (fun p : Input =>
      nullSchurSymRead three row.q (nullPriorValues p).1 (nullPriorValues p).2) nullPriorArms :=
    (hF.add hFS).div_const 2
  have hPrice : Integrable row.price nullPriorArms :=
    (integrable_finsetSum _ (fun k _ => (nullSchurBasisRead_integrable (nullSchurNodeBasis k)).const_mul _)).div_const _
  have hP := positive_arm SATModel.Boundary.regular SATModel.Boundary.rate
  have hPa : ∀ᵐ p : Input ∂nullPriorArms, 0<p.1.val := Measure.quasiMeasurePreserving_fst.ae hP
  have hPb : ∀ᵐ p : Input ∂nullPriorArms, 0<p.2.val := Measure.quasiMeasurePreserving_snd.ae hP
  have hh := integral_mono_ae hSym hPrice (by
    filter_upwards [hPa,hPb] with p hp₁ hp₂
    exact nullSchurChart_le row three hC p hp₁ hp₂)
  rw [symRead_eq three hq] at hh
  exact hh.trans (nullSchurNode_price_budget hRow)

end Response.SATSign
