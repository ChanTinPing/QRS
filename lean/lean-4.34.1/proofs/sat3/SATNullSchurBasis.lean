module

public import SATNullSchurThreeTail
public import SATSelectedHighEnvelope
public import Response.SATSign.MeshBase
@[expose] public section

/-! The outward moment boxes of the genuine two-arm law for the proper
Schur-node dual certificates. -/

noncomputable section
namespace Response.SATSign
open Finset Set MeasureTheory
open Response.ER (UnitInterval)
open Response.SAT
open SATModel.Boundary (in_box rate_pos)
open SATModel.Field.Mesh (order left right anchors)
local notation "P" => SATModel.Boundary.prior
local notation "d₀" => SATModel.Boundary.rate

private def priorDecimalBox (j : ℕ) : Box :=
  if j=0 then ⟨10^10,10^10⟩ else ⟨left (j-1),right (j-1)⟩

private theorem priorDecimalBox_sound {j : ℕ} (hj : j≤12) :
    (priorDecimalBox j).Holds (10^10) (lawMoment P j) := by
  have hOrd : ∀ i : Fin 12, order i.val=i.val+1 := by decide +kernel
  cases j with
  | zero => simp [priorDecimalBox,Box.Holds,lawMoment]
  | succ k =>
    have hk : k<12 := by omega
    have h := anchors in_box k
    rw [hOrd ⟨k,hk⟩] at h
    change (left k:ℝ)≤10^10*lawMoment P (k+1) ∧
      10^10*lawMoment P (k+1)≤(right k:ℝ) at h
    norm_num [Box.Holds,priorDecimalBox] at h ⊢
    exact h

private def priorGridBox (j : ℕ) : Box := (priorDecimalBox j).rescale (10^10) orbitScale

private theorem priorGridBox_sound {j : ℕ} (hj : j≤12) :
    (priorGridBox j).Holds orbitScale (lawMoment P j) :=
  Box.holds_rescale (by decide) (by decide) (priorDecimalBox_sound hj)

def nullSchurIntervalSum (f : ℕ→Box) : ℕ→Box
  | 0 => ⟨0,0⟩
  | n+1 => (nullSchurIntervalSum f n).add (f n)

theorem nullSchurIntervalSum_sound {f : ℕ→Box} {x : ℕ→ℝ} {d : ℤ} {n : ℕ}
    (h : ∀ k∈range n, (f k).Holds d (x k)) :
    (nullSchurIntervalSum f n).Holds d (∑ k∈range n, x k) := by
  induction n with
  | zero => simp [nullSchurIntervalSum,Box.Holds]
  | succ n ih =>
    rw [nullSchurIntervalSum,sum_range_succ]
    exact Box.holds_add (ih (fun k hk=>h k (mem_range.mpr ((mem_range.mp hk).trans n.lt_succ_self))))
      (h n (mem_range.mpr n.lt_succ_self))

private def armExpoCoefficient (j k : ℕ) : ℤ := (-1)^(k+1)*(j.choose (k+1):ℤ)

private def selectedRateBox : Box := (Box.mk 640017 640018).rescale (10^5) orbitScale

private theorem selectedRateBox_sound : selectedRateBox.Holds orbitScale d₀ := by
  have h : (Box.mk 640017 640018).Holds (10^5) d₀ := by
    rcases selected_warning_rate_bounds with ⟨hl,hu⟩
    norm_num [Box.Holds]
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  exact Box.holds_rescale (by decide) (by decide) h

private def armExpoBox (j : Fin 5) : Box :=
  let f (k : ℕ) := ((priorGridBox (k+1)).squareGrid orbitScale).scale (armExpoCoefficient j.val k)
  selectedRateBox.mulGrid orbitScale (nullSchurIntervalSum f j.val)

private theorem armExpoBox_sound (j : Fin 5) :
    (armExpoBox j).Holds orbitScale (d₀*(pairMoment P j.val-1)) := by
  have h₀ : lawMoment P 0=1 := by simp [lawMoment]
  have hEq : pairMoment P j.val-1 =
      ∑ k∈range j.val, (armExpoCoefficient j.val k:ℝ)*(lawMoment P (k+1))^2 := by
    rw [pairMoment_formula,sum_range_succ',h₀]
    simp only [pow_zero,one_mul,one_pow,Nat.choose_zero_right,Nat.cast_one,add_sub_cancel_right,
      armExpoCoefficient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [hEq]
  unfold armExpoBox
  apply Box.holds_mulGrid (by decide) selectedRateBox_sound
  apply nullSchurIntervalSum_sound
  intro k hk
  have hlt := mem_range.mp hk
  have hj := j.isLt
  have hM := priorGridBox_sound (j:=k+1) (by omega)
  have hP : (0:ℤ)≤(priorGridBox (k+1)).lo := by
    unfold priorGridBox priorDecimalBox
    simp only [Nat.add_one_ne_zero,Nat.add_sub_cancel]
    exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (by decide)) (by decide)
  rw [pow_two]
  exact Box.holds_scale (Box.holds_squareGrid (by decide) hP hM)

private def armMomentBox (j : Fin 5) : Box :=
  ⟨(expEnclosure (armExpoBox j).lo).lo,(expEnclosure (armExpoBox j).hi).hi⟩

private theorem armMomentBox_sound (j : Fin 5) :
    (armMomentBox j).Holds orbitScale (lawMoment (armPrior d₀ P) j.val) := by
  have hE : ∀ i : Fin 5, |(armExpoBox i).lo|≤32*orbitScale ∧ |(armExpoBox i).hi|≤32*orbitScale := by
    decide +kernel
  obtain ⟨hl,hu⟩ := hE j
  have hScale : (0:ℝ)<orbitScale := by exact_mod_cast (show 0<orbitScale by decide)
  obtain ⟨hA,hB⟩ := armExpoBox_sound j
  have hL : ((armExpoBox j).lo:ℝ)/orbitScale≤d₀*(pairMoment P j.val-1) :=
    (div_le_iff₀ hScale).mpr (by rw [mul_comm]; exact hA)
  have hU : d₀*(pairMoment P j.val-1)≤((armExpoBox j).hi:ℝ)/orbitScale :=
    (le_div_iff₀ hScale).mpr (by rw [mul_comm]; exact hB)
  rw [armPrior_power rate_pos.le]
  exact ⟨(expEnclosure_sound _ hl).1.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) hScale.le),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hScale.le).trans (expEnclosure_sound _ hu).2⟩

inductive SchurNullBasis where
  | output (k : Fin 13)
  | arm (i j : Fin 5)

def nullSchurBasisRead (basis : SchurNullBasis) (p : Input) : ℝ :=
  match basis with
  | .output k => ((nullPriorValues p).1^k.val+(nullPriorValues p).2^k.val)/2
  | .arm i j => (p.1.val^i.val*p.2.val^j.val+p.1.val^j.val*p.2.val^i.val)/2

def nullSchurBasisBox : SchurNullBasis→Box
  | .output k => priorGridBox k.val
  | .arm i j => (armMomentBox i).mulGrid orbitScale (armMomentBox j)

theorem nullSchurBasisRead_integrable (basis : SchurNullBasis) :
    Integrable (nullSchurBasisRead basis) nullPriorArms := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  have hm : Measurable (nullSchurBasisRead basis) := by
    cases basis with
    | output k =>
      have hU : Measurable (fun p : Input => (nullPriorValues p).1) := measurable_fst.comp nullPriorValues_meas
      have hV : Measurable (fun p : Input => (nullPriorValues p).2) := measurable_snd.comp nullPriorValues_meas
      exact ((hU.pow_const k.val).add (hV.pow_const k.val)).div measurable_const
    | arm i j => unfold nullSchurBasisRead; fun_prop
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  have hb (x : UnitInterval) (k : ℕ) : x.val^k∈Icc (0:ℝ) 1 :=
    ⟨pow_nonneg x.property.1 _,pow_le_one₀ x.property.1 x.property.2⟩
  change ‖nullSchurBasisRead basis p‖≤1
  cases basis with
  | output k =>
    have hU := hb (report p.1 p.2) k.val
    have hV := hb (nullOrientation p) k.val
    change ‖((report p.1 p.2).val^k.val+(nullOrientation p).val^k.val)/2‖≤1
    rw [Real.norm_of_nonneg (div_nonneg (add_nonneg hU.1 hV.1) (by norm_num))]
    linarith only [hU.2,hV.2]
  | arm i j =>
    have hcalc (k l : ℕ) : p.1.val^k*p.2.val^l∈Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hb _ k).1 (hb _ l).1, (mul_le_of_le_one_right (hb _ k).1 (hb _ l).2).trans (hb _ k).2⟩
    have ha := hcalc i.val j.val
    have hb' := hcalc j.val i.val
    change ‖(p.1.val^i.val*p.2.val^j.val+p.1.val^j.val*p.2.val^i.val)/2‖≤1
    rw [Real.norm_of_nonneg (div_nonneg (add_nonneg ha.1 hb'.1) (by norm_num))]
    linarith only [ha.2,hb'.2]

private theorem outputMoment_eq (k : ℕ) :
    (∫ p : Input, ((nullPriorValues p).1^k+(nullPriorValues p).2^k)/2 ∂nullPriorArms)=lawMoment P k := by
  let F (u : UnitInterval) := u.val^k
  have hF : Continuous F := continuous_subtypeVal.pow k
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  have hU : (∫ p : Input, F (report p.1 p.2) ∂nullPriorArms)=lawMoment P k := by
    change (∫ p : Input, F ((Function.uncurry report) p) ∂nullPriorArms)=_
    rw [← integral_map report_meas.aemeasurable hF.measurable.aestronglyMeasurable]
    exact congrArg (fun ρ : Response.ER.Law=>lawMoment ρ k) SATModel.Boundary.stationary
  have hV : (∫ p : Input, F (nullOrientation p) ∂nullPriorArms)=lawMoment P k := by
    rw [← integral_map nullOrientation_meas.aemeasurable hF.measurable.aestronglyMeasurable,nullOrientation_map]
    rfl
  have hUI : Integrable (fun p : Input=>F (report p.1 p.2)) nullPriorArms := by
    apply (integrable_map_measure hF.measurable.aestronglyMeasurable report_meas.aemeasurable).mp
    exact compact_int hF
  have hVI : Integrable (fun p : Input=>F (nullOrientation p)) nullPriorArms := by
    apply (integrable_map_measure hF.measurable.aestronglyMeasurable nullOrientation_meas.aemeasurable).mp
    exact compact_int hF
  change (∫ p : Input, (F (report p.1 p.2)+F (nullOrientation p))/2 ∂nullPriorArms)=_
  rw [integral_div,integral_add hUI hVI,hU,hV]
  ring

/-- The coefficient basis used by the Schur dual rows has a verified
expectation enclosure under the actual selected two-arm measure. -/
theorem nullSchurBasisBox_sound (basis : SchurNullBasis) :
    (nullSchurBasisBox basis).Holds orbitScale (∫ p, nullSchurBasisRead basis p ∂nullPriorArms) := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  cases basis with
  | output k =>
    unfold nullSchurBasisBox nullSchurBasisRead
    rw [outputMoment_eq]
    exact priorGridBox_sound (by have := k.isLt; omega)
  | arm i j =>
    let A := armPrior d₀ P
    let f (k : Fin 5) (p : UnitInterval) := p.val^k.val
    have hF (k : Fin 5) : Continuous (f k) := continuous_subtypeVal.pow _
    have hI (k l : Fin 5) : Integrable (fun p : Input => f k p.1*f l p.2) nullPriorArms :=
      compact_int (((hF k).comp continuous_fst).mul ((hF l).comp continuous_snd))
    have hE (k l : Fin 5) : (∫ p : Input, f k p.1*f l p.2 ∂nullPriorArms)=lawMoment A k.val*lawMoment A l.val :=
      integral_prod_mul _ _
    change ((armMomentBox i).mulGrid orbitScale (armMomentBox j)).Holds orbitScale
      (∫ p : Input, (f i p.1*f j p.2+f j p.1*f i p.2)/2 ∂nullPriorArms)
    rw [integral_div,integral_add (hI i j) (hI j i),hE,hE]
    rw [mul_comm (lawMoment A j.val) (lawMoment A i.val),← two_mul,mul_div_cancel_left₀ _ (by norm_num)]
    exact Box.holds_mulGrid (by decide) (armMomentBox_sound i) (armMomentBox_sound j)

end Response.SATSign
