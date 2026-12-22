module

public import BookPrivateCavitySameMStaticTrueDegreeGateFiniteGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Topology Interval Classical
noncomputable section

theorem degree_gate_limit_taylor (P D K : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1)) (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (hK : ContinuousOn K (Icc (0:ℝ) 1))
    (h : ∀ a∈Ioo (0:ℝ) 1,HasDerivAt P (D a) a ∧ HasDerivAt D (K a) a) :
    (∫ a in (0:ℝ)..1,(1-a)*K a)=P 1-P 0-D 0 := by
  have h1 : ContinuousOn (fun a:ℝ=>1-a) (Icc (0:ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hd (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : HasDerivAt
      (fun a=>P a+(1-a)*D a) ((1-a)*K a) a := by
    have hh := (h a ha).1.add (((hasDerivAt_id a).const_sub (1:ℝ)).mul (h a ha).2)
    convert hh using 1
    · rfl
    simp only [id_eq]
    ring
  have hI : IntervalIntegrable (fun a:ℝ=>(1-a)*K a) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact h1.mul hK
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) (hP.add (h1.mul hD)) hd hI]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- Exact cancellation survives passage from the finite uniform
priority ranks to the genuine synchronized infinite cover. Its
integral is the difference between all-on and all-off type gates,
not a claimed replacement by a distinct physical deletion process. -/
theorem degree_gate_infinite_sync_generator (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (hsize : s.roster.card≤s.graph.length)
    (e : Edge) (he : e∈s.graph) :
    ∃ P D K : Offer→ℝ→ℝ,
      (∀ t,TendstoUniformlyOn (degreeGateSyncPay s T e (fun _=>true) t) (P t) atTop (Icc (0:ℝ) 1) ∧
      TendstoUniformlyOn (degreeGateSyncSlope s T e (fun _=>true) t) (D t) atTop (Icc (0:ℝ) 1) ∧
      TendstoUniformlyOn (degreeGateSyncCurv s T e (fun _=>true) t) (K t) atTop (Icc (0:ℝ) 1) ∧
      ∀ a∈Ioo (0:ℝ) 1,HasDerivAt (P t) (D t a) a ∧ HasDerivAt (D t) (K t a) a) ∧
      (∑ t∈T,D t 0)=0 ∧
      (∑ t∈T,(P t 1-P t 0))=∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*K t a := by
  choose P D K h using fun t=>degree_gate_sync_uniform_derivative_limits μ s T hs hsize e he (fun _=>true) t
  have hDzero : (∑ t∈T,D t 0)=0 := by
    have hT : Tendsto (fun j=>∑ t∈T,degreeGateSyncSlope s T e (fun _=>true) t j 0)
        atTop (𝓝 (∑ t∈T,D t 0)) :=
      tendsto_finsetSum T (fun t _=>(h t).2.1.tendsto_at (by norm_num))
    have hZ : (fun j=>∑ t∈T,degreeGateSyncSlope s T e (fun _=>true) t j 0)
        = fun _=>0 := funext (degree_gate_finite_sync_first_cancel s T hs e)
    rw [hZ] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  refine ⟨P,D,K,h,hDzero,?_⟩
  · have hI (t : Offer) :
        (∫ a in (0:ℝ)..1,(1-a)*K t a)=P t 1-P t 0-D t 0 := by
      have hP := (h t).1.continuousOn (Filter.Eventually.frequently <| Filter.Eventually.of_forall (fun j=>
        (continuous_iff_continuousAt.mpr (fun a=>
          (degree_gate_mean_hasDerivAt _ _ _ a).continuousAt)).continuousOn))
      have hD := (h t).2.1.continuousOn (Filter.Eventually.frequently <| Filter.Eventually.of_forall (fun j=>
        (continuous_iff_continuousAt.mpr (fun a=>
          (degree_gate_slope_hasDerivAt _ _ _ a).continuousAt)).continuousOn))
      have hK := (h t).2.2.1.continuousOn (Filter.Eventually.frequently <| Filter.Eventually.of_forall (fun j=>
        (degree_gate_curv_continuous _ _ _).continuousOn))
      exact degree_gate_limit_taylor (P t) (D t) (K t) hP hD hK (h t).2.2.2
    rw [sum_congr rfl (fun t _=>hI t)]
    simp only [sum_sub_distrib,hDzero,sub_zero]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
