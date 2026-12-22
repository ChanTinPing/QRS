module

public import BookPrivateCavitySameMStaticTrueDegreeGateFiniteCompare
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory Filter
open scoped Topology
noncomputable section

def degreeGateTail (C B : ℝ) (d : ℕ) : ℝ := C*B^d/((d+1).factorial:ℝ)

theorem degree_gate_tail_nonnegative (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (d : ℕ) :
    0≤degreeGateTail C B d := by unfold degreeGateTail; positivity

theorem degree_gate_tail_tendsto_zero (C B : ℝ) (hC : 0≤C) (hB : 0≤B) :
    Tendsto (degreeGateTail C B) atTop (𝓝 0) := by
  have h := ((Real.summable_pow_div_factorial B).tendsto_atTop_zero).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero (degree_gate_tail_nonnegative C B hC hB) (fun d=>?_) h
  unfold degreeGateTail
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hC
  exact_mod_cast Nat.factorial_le (Nat.le_succ d)

theorem degree_gate_tail_weight_tendsto (C B A : ℝ) (hC : 0≤C) (hB : 0≤B) (hA : 0≤A) :
    Tendsto (fun d=>A^d*degreeGateTail C B d) atTop (𝓝 0) := by
  apply (degree_gate_tail_tendsto_zero C (A*B) hC (mul_nonneg hA hB)).congr
  intro d
  simp only [degreeGateTail,mul_pow]
  ring

/-- The actual root survival probability in the synthetic infinite
incidence cover is the complete-metric limit of its finite uniform
priority scans, with a factorial error uniform over fixed masks. -/
theorem degree_gate_root_limit_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) :
    ∃ q : ℝ,Tendsto (degreeGateFiniteRoot s T e m) atTop (𝓝 q) ∧
      ∀ d,|degreeGateFiniteRoot s T e m d-q|≤degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := by
  let F := degreeGateFiniteRoot s T e m
  let R := degreeGateTail (T.card:ℝ) (3*(T.card:ℝ))
  have hR : Tendsto R atTop (𝓝 0) := degree_gate_tail_tendsto_zero _ _ (by positivity) (by positivity)
  have hBound {d j : ℕ} (hdj : d≤j) : |F j-F d|≤R d :=
    degree_gate_finite_root_approx μ s T hs e he m hdj
  have hC : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hR.eventually (Iio_mem_nhds hε))
    refine ⟨J,fun d hd j hj=>?_⟩
    rw [Real.dist_eq]
    by_cases h : j≤d
    · exact (hBound h).trans_lt (hJ j hj)
    · rw [abs_sub_comm]
      exact (hBound (show d≤j by omega)).trans_lt (hJ d hd)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨q,hq,fun d=>?_⟩
  rw [abs_sub_comm]
  have hh : Tendsto (fun j=>|F j-F d|) atTop (𝓝 |q-F d|) := (hq.sub tendsto_const_nhds).abs
  exact le_of_tendsto hh ((eventually_ge_atTop d).mono (fun j hj=>hBound hj))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
