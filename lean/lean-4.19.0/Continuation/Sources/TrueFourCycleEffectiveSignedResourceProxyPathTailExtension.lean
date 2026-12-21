module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTailNoAtom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Replace only above-window mass by a continuous tail supported in
(1,2]. The real deletion clock law and its sentinel are unchanged;
this is an auxiliary extension for global-continuity lemmas. -/
def effectiveProxyPortTailExtension (ν : Measure ℝ) : Measure ℝ :=
  ν.restrict (Iic 1) + ν (Ioi 1) • volume.restrict (Ioc 1 2)

theorem effective_proxy_port_tail_extension_univ (ν : Measure ℝ) :
    effectiveProxyPortTailExtension ν univ=ν univ := by
  have H : ν (Iic (1:ℝ))+ν (Ioi (1:ℝ))=ν univ := by
    rw [←measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,Iic_union_Ioi]
  have hv : volume (Ioc (1:ℝ) 2)=1 := by rw [Real.volume_Ioc]; norm_num
  simpa only [effectiveProxyPortTailExtension,Measure.add_apply,Measure.smul_apply,
    Measure.restrict_apply_univ,hv,smul_eq_mul,mul_one] using H

instance effectiveProxyPortTailExtension_probability (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (effectiveProxyPortTailExtension ν) :=
  ⟨by rw [effective_proxy_port_tail_extension_univ,measure_univ]⟩

theorem effective_proxy_port_tail_extension_below_one
    (ν : Measure ℝ) {t : ℝ} (ht : t≤1) :
    effectiveProxyPortTailExtension ν (Ioi t)=ν (Ioi t) := by
  have hSub : Ioc (1:ℝ) 2⊆Ioi t := fun _ h=>lt_of_le_of_lt ht h.1
  have hSub' : Ioi (1:ℝ)⊆Ioi t := Ioi_subset_Ioi ht
  have hV : volume (Ioi t∩Ioc (1:ℝ) 2)=1 := by
    rw [inter_eq_right.mpr hSub,Real.volume_Ioc]
    norm_num
  have hDis : Disjoint (Ioi t∩Iic (1:ℝ)) (Ioi (1:ℝ)) :=
    (Iic_disjoint_Ioi le_rfl).mono_left inter_subset_right
  have hU : (Ioi t∩Iic (1:ℝ))∪Ioi 1=Ioi t := by
    ext x
    constructor
    · exact fun h=>h.elim And.left (fun hx=>hSub' hx)
    · intro hx
      by_cases h : x≤1
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
  unfold effectiveProxyPortTailExtension
  simp only [Measure.add_apply,Measure.restrict_apply measurableSet_Ioi,
    Measure.smul_apply,hV,smul_eq_mul,mul_one]
  rw [←measure_union hDis measurableSet_Ioi,hU]

theorem effective_proxy_port_tail_extension_same_physical
    (ν : Measure ℝ) {t : ℝ} (ht : t≤1) :
    offLifetimeTail (effectiveProxyPortTailExtension ν) t=offLifetimeTail ν t := by
  unfold offLifetimeTail
  rw [effective_proxy_port_tail_extension_below_one ν ht]

theorem effective_proxy_port_tail_extension_noAtoms
    (ν : Measure ℝ) (hν : ∀ t≤(1:ℝ),ν ({t}:Set ℝ)=0) :
    NoAtoms (effectiveProxyPortTailExtension ν) := by
  constructor
  intro t
  have hA : ν ({t}∩Iic (1:ℝ))=0 := by
    by_cases ht : t≤1
    · exact measure_mono_null inter_subset_left (hν t ht)
    · have H : ({t}:Set ℝ)∩Iic 1=∅ := by
        ext x
        constructor
        · rintro ⟨hx,hx'⟩
          have hx₁ : x=t := Set.mem_singleton_iff.mp hx
          exact (ht (by simpa only [←hx₁] using hx')).elim
        · intro hx
          exact False.elim hx
      rw [H,measure_empty]
  have hB : volume ({t}∩Ioc (1:ℝ) 2)=0 :=
    measure_mono_null inter_subset_left (measure_singleton t)
  unfold effectiveProxyPortTailExtension
  simp only [Measure.add_apply,Measure.restrict_apply (measurableSet_singleton t),
    Measure.smul_apply,hA,hB,smul_zero,add_zero]

theorem effective_proxy_port_tail_extension_continuous
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ t≤(1:ℝ),ν ({t}:Set ℝ)=0) :
    Continuous (offLifetimeTail (effectiveProxyPortTailExtension ν)) := by
  letI : NoAtoms (effectiveProxyPortTailExtension ν) :=
    effective_proxy_port_tail_extension_noAtoms ν hν
  exact continuous_iff_continuousAt.mpr
    (fun t => effective_life_tail_continuous_at_no_atom _ (measure_singleton t))

#print axioms effective_proxy_port_tail_extension_same_physical
#print axioms effective_proxy_port_tail_extension_noAtoms
end
end JSP960.TrueFourCycle
