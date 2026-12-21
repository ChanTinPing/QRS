module

public import SATTaggedCancel
@[expose] public section

/-! Quantifying over all inner grid ordinates causes no measurable
selection problem.  Work with the *scaled* slope r = x² L, so that
the entire feasible correspondence is compact, including x=0. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT
open Response.ER (UnitInterval)
open Set Real MeasureTheory

theorem compact_select (C : Set (UnitInterval × ℝ)) (hc : IsCompact C)
    (hf : ∀ v : UnitInterval, ∃ r : ℝ, (v,r) ∈ C) :
    ∃ r : UnitInterval → ℝ, Measurable r ∧ ∀ v, (v,r v) ∈ C := by
  let F (v : UnitInterval) := {r : ℝ | (v,r) ∈ C}
  have h (v : UnitInterval) : IsCompact (F v) := by
    apply (hc.image continuous_snd).of_isClosed_subset
    · exact hc.isClosed.preimage (continuous_const.prodMk continuous_id)
    · exact fun r hr => ⟨(v,r),hr,rfl⟩
  let r (v : UnitInterval) := sInf (F v)
  have hm (v : UnitInterval) : (v,r v) ∈ C := (h v).sInf_mem (hf v)
  refine ⟨r,measurable_of_Iic fun b => ?_,hm⟩
  have he : r ⁻¹' Iic b = Prod.fst '' (C ∩ Prod.snd ⁻¹' Iic b) := by
    ext v
    constructor
    · exact fun hv => ⟨(v,r v),⟨hm v,hv⟩,rfl⟩
    · rintro ⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩
      exact le_trans (csInf_le (h w).bddBelow (show t ∈ F w from hw))
        (show t ≤ b from ht)
  rw [he]
  exact ((hc.inter_right (isClosed_Iic.preimage continuous_snd)).image
    continuous_fst).isClosed.measurableSet

def graph (A : Input → ℝ) (D : ℝ) : Set (UnitInterval × ℝ) :=
  {z | |z.2| ≤ 1+z.1.val*D} ∩
    ⋂ u : UnitInterval, {z | (√u.val-u.val)*√z.1.val ≤
      z.1.val*A (z.1,u)+(u.val-z.1.val)*z.2}

theorem compact_graph {A : Input → ℝ} (hA : Continuous A)
    {D : ℝ} (hd : 0 ≤ D) : IsCompact (graph A D) := by
  apply (isCompact_univ.prod (isCompact_Icc (a := -(1+D)) (b := 1+D))).of_isClosed_subset
  · unfold graph
    refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) ?_
    refine isClosed_iInter fun u => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨v,r⟩ ⟨hv,_⟩
    refine ⟨Set.mem_univ _,abs_le.mp ?_⟩
    exact le_trans (show |r| ≤ 1+v.val*D from hv)
      (add_le_add (le_refl _) (mul_le_of_le_one_left hd v.property.2))

theorem dust_compact {Γ : ChannelLaw} (hc : Calibrated Response.SATModel.Boundary.prior Γ)
    {A : Input → ℝ} (hA : Continuous A)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ v : UnitInterval, 0 < v.val → ∃ s : ℝ, |s| ≤ invValue v+D ∧
      ∀ u : UnitInterval, Frame.dust (v,u) ≤ A (v,u)+(u.val-v.val)*s) :
    (∫ u : Input, Frame.dust u ∂MidCut.law Γ) ≤ ∫ u, A u ∂MidCut.law Γ := by
  have hf (v : UnitInterval) : ∃ r : ℝ, (v,r) ∈ graph A D := by
    rcases v.property.1.eq_or_lt with he | hp
    · refine ⟨0,?_⟩
      simp [graph,← he]
    obtain ⟨s,hs,hw⟩ := h v hp
    refine ⟨v.val*s,?_,mem_iInter.mpr fun u => ?_⟩
    · change |v.val*s| ≤ 1+v.val*D
      rw [abs_mul,abs_of_pos hp]
      have h₀ := mul_le_mul_of_nonneg_left hs hp.le
      rwa [mul_add,invValue,mul_inv_cancel₀ hp.ne'] at h₀
    · change (√u.val-u.val)*√v.val ≤ v.val*A (v,u)+(u.val-v.val)*(v.val*s)
      have hw' : (√u.val-u.val)/√v.val ≤ A (v,u)+(u.val-v.val)*s := hw u
      have hb := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sqrt_pos_of_pos hp)).mp hw') (sqrt_nonneg v.val)
      rw [mul_assoc, Real.mul_self_sqrt hp.le] at hb
      linarith only [hb]
  obtain ⟨r,hm,hr⟩ := compact_select _ (compact_graph hA hd) hf
  refine dust_charge hc hA (hm.div measurable_subtypeVal) (D := D) ?_ ?_
  · intro v
    change |r v/v.val| ≤ v.val⁻¹+D
    rcases v.property.1.eq_or_lt with he | hp
    · simpa only [← he,div_zero,abs_zero,inv_zero,zero_add] using hd
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul,inv_mul_cancel₀ hp.ne',mul_comm D]
    exact (hr v).1
  · rintro ⟨v,u⟩ hp
    change 0 < v.val at hp
    have hb : (√u.val-u.val)*√v.val ≤ v.val*A (v,u)+(u.val-v.val)*r v :=
      mem_iInter.mp (hr v).2 u
    change (√u.val-u.val)/√v.val ≤ A (v,u)+(u.val-v.val)*(r v/v.val)
    rw [div_le_iff₀ (sqrt_pos_of_pos hp)]
    apply (mul_le_mul_iff_left₀ (sqrt_pos_of_pos hp)).mp
    rw [mul_assoc,Real.mul_self_sqrt hp.le]
    convert hb using 1
    field_simp

#print axioms dust_compact
end Response.SATSign.Tagged