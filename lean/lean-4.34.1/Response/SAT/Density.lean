module

public import Response.SAT.Inverse
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation

def SafeArm (A : ChannelLaw) :=
  (∀ᵐ p ∂A.toMeasure, 0 < p.1.val) ∧ Integrable (fun p => reciprocal p.1) A.toMeasure

theorem Calibrated.safe {ρ : Law} {A : ChannelLaw} (h : Calibrated ρ A) (hr : safe ρ) :
    SafeArm A := by
  obtain ⟨hh,hi⟩ := hr
  rw [← h.fst] at hh hi
  exact ⟨(ae_map_iff measurable_fst.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)).mp hh,
    hi.comp_measurable measurable_fst⟩

abbrev Arms := Input × Input
def lost (p : Input) := (1-p.1.val)*(1-p.2.val)
def bill (p : Arms) := adjusted (lost (after p)) (lost (before p))
def denom (p : Arms) := applyVal alive (before p)

theorem closed (p : Input) : 1-lost p = applyVal alive p := by
  unfold lost applyVal alive W; ring

theorem lost_limits (p : Input) :
    0 ≤ lost p ∧ lost p ≤ 1-p.1.val ∧ lost p ≤ 1-p.2.val := by
  have a := sub_nonneg.mpr p.1.property.2
  have b := sub_nonneg.mpr p.2.property.2
  exact ⟨mul_nonneg a b,mul_le_of_le_one_right a (sub_le_self _ p.2.property.1),
    mul_le_of_le_one_left b (sub_le_self _ p.1.property.1)⟩

variable {A B : ChannelLaw}

theorem fees_integrable (ha : SafeArm A) (hb : SafeArm B) :
    Integrable (fun p => logCost (like p)) (coupled A B) ∧
    Integrable bill (coupled A B) ∧ Integrable (fun p => (denom p)⁻¹) (coupled A B) := by
  have hx : ∀ᵐ p ∂coupled A B, 0 < p.1.1.val := Measure.quasiMeasurePreserving_fst.ae ha.1
  have hy : ∀ᵐ p ∂coupled A B, 0 < p.2.1.val := Measure.quasiMeasurePreserving_snd.ae hb.1
  have hh : ∀ᵐ p ∂coupled A B,
      |logCost (like p)| ≤ 1 + reciprocal p.1.1 * reciprocal p.2.1 ∧
      |bill p| ≤ reciprocal p.1.1 ∧ |(denom p)⁻¹| ≤ reciprocal p.1.1 := by
    filter_upwards [hx,hy] with p hp hq
    have hv := lost_limits (after p)
    have hu := lost_limits (before p)
    have ht := costs ⟨hv.1,hv.2.1.trans (sub_le_self _ (after p).1.property.1)⟩
      hu.2.1 hu.2.2 (sub_lt_self _ hp) (sub_lt_self _ hq)
    simp only [raw,closed,sub_sub_cancel] at ht
    refine ⟨ht.1,ht.2,?_⟩
    have hm : p.1.1.val ≤ denom p := by
      rw [denom,← closed]
      exact le_sub_comm.mp hu.2.1
    rw [abs_of_nonneg (inv_nonneg.mpr (hp.le.trans hm))]
    simpa [reciprocal] using one_div_le_one_div_of_le hp hm
  have hi := ha.2.comp_fst B.toMeasure
  refine ⟨?_,?_,?_⟩
  · apply ((integrable_const (μ := coupled A B) (1:ℝ)).add (ha.2.mul_prod hb.2)).mono'
      (continuous_mul_log.measurable.comp like_meas).aestronglyMeasurable
    exact hh.mono fun _ h => (Real.norm_eq_abs _).le.trans h.1
  · apply hi.mono' (show Measurable bill by
      unfold bill adjusted logCost lost after before; fun_prop).aestronglyMeasurable
    exact hh.mono fun _ h => (Real.norm_eq_abs _).le.trans h.2.1
  apply hi.mono' (show Measurable (fun p => (denom p)⁻¹) by
    unfold denom applyVal alive W before; fun_prop).aestronglyMeasurable
  exact hh.mono fun _ h => (Real.norm_eq_abs _).le.trans h.2.2
end Response.SAT
