module

public import SATReverseOpposingCost
@[expose] public section

/-! The XXV §5 one-sided response lemma for the two actual signed laws.
The error is averaged under the normalized root socket law. No lower
bound on any individual cell probability is required. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


theorem single_budget {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s,singleCost s * ENNReal.ofReal δ ≤ massFactor * ENNReal.ofReal ε := by
  have hp : 0 < massFactor * ENNReal.ofReal ε :=
    pos_iff_ne_zero.mpr (mul_ne_zero massFactor_ne (ENNReal.ofReal_pos.mpr hε).ne')
  have hu : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s,singleCost s * ENNReal.ofReal δ ≤ massFactor * ENNReal.ofReal ε := by
    refine eventually_all.mpr fun s=>?_
    have ht := ENNReal.Tendsto.const_mul (a:=singleCost s) hu (Or.inr (singleCost_fin s))
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds hp)).mono (fun _ h=>le_of_lt h)
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ from self_mem_nhdsWithin).and he).exists

theorem singleSide_actual : SingleSide := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := single_budget hε
  filter_upwards [CountableFixed.eliminate_reverse hδ] with n hn
  intro Δ h
  obtain ⟨K,_,ha,hv,hc⟩ := hn Δ h
  refine ⟨dropSign K,oneSided_drop K,fun s=>?_⟩
  have he := (real_cost h K hδ ha hv hc s).trans (ht s)
  rw [payAt_real] at he
  have ht' : massFactor ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    ((ENNReal.mul_le_mul_iff_right massFactor_ne ht').mp he)

#print axioms singleSide_actual
end Response.SATModel.ReverseReport
