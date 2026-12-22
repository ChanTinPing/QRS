module

-- Source-only: a continuous probability lifetime for the exact limiting private survival.
public import TrueFourCycleEffectiveDeadlineRectangle
public import Mathlib.MeasureTheory.Measure.Stieltjes
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def adjacentPhysicalClip (t : ℝ) : ℝ := max 0 (min t 1)
def adjacentPostUnitRamp (t : ℝ) : ℝ := max 0 (min 1 (2-t))

theorem adjacentPhysicalClip_mem (t : ℝ) : adjacentPhysicalClip t∈Icc 0 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

def adjacentCommonTailExtend (m : ℝ→ℝ) (t : ℝ) : ℝ :=
  m (adjacentPhysicalClip t)*adjacentPostUnitRamp t

theorem adjacentCommonTailExtend_eq {m : ℝ→ℝ} {t : ℝ} (ht : t∈Icc 0 1) :
    adjacentCommonTailExtend m t=m t := by
  have h : (1:ℝ)≤2-t := by linarith [ht.2]
  simp [adjacentCommonTailExtend,adjacentPhysicalClip,adjacentPostUnitRamp,
    min_eq_left ht.2,max_eq_right ht.1,min_eq_left h]

/-- A prescribed tail is realized on the entire physical unit window.
Outside it the tail is extended continuously to 0 by time 2. -/
theorem adjacent_physical_survival_has_continuous_lifetime (m : ℝ→ℝ)
    (hc : Continuous m) (ha : AntitoneOn m (Icc 0 1))
    (hNon : ∀ t∈Icc 0 1,0≤ m t) (h0 : m 0=1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Continuous (offLifetimeTail μ) ∧
      ∀ t∈Icc 0 1,offLifetimeTail μ t=m t := by
  let G := adjacentCommonTailExtend m
  have hGnon (t : ℝ) : 0≤G t := mul_nonneg (hNon _ (adjacentPhysicalClip_mem _)) (le_max_left _ _)
  have hC : Continuous G :=
    (hc.comp (continuous_const.max (continuous_id.min continuous_const))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
  have hG : Antitone G := by
    intro s t hst
    have hClip : adjacentPhysicalClip s≤adjacentPhysicalClip t :=
      max_le_max_left _ (min_le_min_right _ hst)
    have hRamp : adjacentPostUnitRamp t≤adjacentPostUnitRamp s :=
      max_le_max_left _ (min_le_min_left _ (sub_le_sub_left hst _))
    exact mul_le_mul (ha (adjacentPhysicalClip_mem _) (adjacentPhysicalClip_mem _) hClip)
      hRamp (le_max_left _ _) (hNon _ (adjacentPhysicalClip_mem _))
  let F : StieltjesFunction ℝ :=
    ⟨fun t=>1-G t,fun a b h=>sub_le_sub_left (hG h) _,
      fun t=>(continuous_const.sub hC).continuousWithinAt⟩
  have hL : Tendsto F atBot (𝓝 (0:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    change 0=1-adjacentCommonTailExtend m t
    have h₁ : t≤1 := by linarith
    have h₂ : (1:ℝ)≤2-t := by linarith
    simp [adjacentCommonTailExtend,adjacentPhysicalClip,adjacentPostUnitRamp,
      min_eq_left h₁,max_eq_left ht,min_eq_left h₂,h0]
  have hR : Tendsto F atTop (𝓝 (1:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    change 1=1-adjacentCommonTailExtend m t
    have h₁ : 2-t≤(0:ℝ) := by linarith
    have h₂ : 2-t≤(1:ℝ) := by linarith
    simp [adjacentCommonTailExtend,adjacentPostUnitRamp,min_eq_right h₂,max_eq_left h₁]
  have hTail (t : ℝ) : offLifetimeTail F.measure t=G t := by
    unfold offLifetimeTail
    rw [F.measure_Ioi hR]
    change (ENNReal.ofReal (1-(1-G t))).toReal=G t
    rw [show 1-(1-G t)=G t by ring,ENNReal.toReal_ofReal (hGnon t)]
  refine ⟨F.measure,F.isProbabilityMeasure hL hR,?_,?_⟩
  · rwa [show offLifetimeTail F.measure=G from funext hTail]
  · exact fun t ht=>(hTail t).trans (adjacentCommonTailExtend_eq ht)

#print axioms adjacent_physical_survival_has_continuous_lifetime
end
end JSP960.TrueFourCycle
