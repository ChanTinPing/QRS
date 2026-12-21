module

public import Multiaffine
public import FVGibbsSpec
@[expose] public section

/-! # The multiaffine bound for the actual line couplings -/

namespace Multiaffine
open MeasureTheory ProbabilityTheory Real FVExterior FVGibbs
open InfiniteExterior (Ω)
open scoped ENNReal
noncomputable section

def maxAtom (ν : Measure ℝ) : ℝ≥0∞ := ⨆ t : ℝ, ν {t}

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem maxAtom_lt (h : ∀ t, ν {t} < 1) : maxAtom ν < 1 := by
  by_cases ha : ∃ t, ν {t} ≠ 0
  · obtain ⟨t,ht⟩ := ha
    refine lt_of_le_of_lt (b := max (ν {t}) (1 - ν {t})) ?_
      (max_lt (h t) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ht))
    apply iSup_le
    intro s
    by_cases he : s = t
    · rw [he]
      exact le_max_left _ _
    refine le_trans ?_ (le_max_right _ _)
    rw [← prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.mpr he)
  push Not at ha
  simp [maxAtom, ha]

theorem edge_atom {β : ℝ} (hb : 0 < β) (σ : ℝ) {e : ℤ × ℤ} (he : e.1 < e.2) (t : ℝ) :
    μ ν {ω | tanh (coeff β σ ω e.1 e.2) = t} ≤ maxAtom ν := by
  simp only [coeff,min_eq_left he.le,max_eq_right he.le,Prod.mk.eta]
  have hd : 0 < (e.1 - e.2).natAbs := by omega
  refine tanh_atom (Z := fun ω : Ω => ω e) (by positivity) (fun x => ?_) t
  have hm := congrArg (fun m : Measure ℝ => m {x})
    (Measure.infinitePi_map_eval (fun _ : ℤ × ℤ => ν) e)
  simp only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hm
  exact hm.trans_le (le_iSup (fun z : ℝ => ν {z}) x)

/-- Each input is the hyperbolic tangent of the actual beta-scaled
coupling. The disorder need not have a first or second moment. -/
theorem chain {β : ℝ} (hb : 0 < β) (σ : ℝ)
    {S : Finset (ℤ × ℤ)} (hS : ∀ e ∈ S, e.1 < e.2)
    {c : Finset (ℤ × ℤ) → ℝ} (hc : c S ≠ 0) :
    (1-maxAtom ν)^S.card ≤ μ ν {ω |
      eval S c (fun e => tanh (coeff β σ ω e.1 e.2)) ≠ 0} := by
  let g := fun e : ℤ × ℤ => fun x : ℝ => tanh (β * ((e.1-e.2).natAbs : ℝ)^(-σ) * x)
  have hg (e) : Measurable (g e) := by
    simp only [g, tanh_eq]
    fun_prop
  have hI : iIndepFun (fun e (ω : Ω) => ω e) (μ ν) :=
    iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => ν) (X := fun _ => id)
      (fun _ => measurable_id)
  have he (e) (h : e ∈ S) (ω : Ω) :
      tanh (coeff β σ ω e.1 e.2) = g e (ω e) := by
    simp only [coeff,min_eq_left (hS e h).le,max_eq_right (hS e h).le,Prod.mk.eta,g]
  have heval (ω : Ω) :
      eval S c (fun e => tanh (coeff β σ ω e.1 e.2)) = eval S c (fun e => g e (ω e)) := by
    refine Finset.sum_congr rfl fun T hT => congrArg (c T * ·) ?_
    exact Finset.prod_congr rfl fun e h => he e (Finset.mem_powerset.mp hT h) ω
  simp_rw [heval]
  refine nonzero (hI.comp g hg) (fun i => (hg i).comp (measurable_pi_apply _)) hc ?_
  intro e h t
  simpa only [Function.comp_apply, he e h] using edge_atom (ν := ν) hb σ (hS e h) t

end
end Multiaffine
