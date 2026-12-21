module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorLimit
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter Metric JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology Interval
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

omit [DecidableEq T] in
theorem degree_gate_parameter_vector_eval_norm
    (A B : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (x : ClockWindow×ClockWindow) :
    ‖A x-B x‖≤‖A-B‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg (A-B))).mp le_rfl x

theorem degree_gate_parameter_vector_eval_tendsto (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a t : ℝ) (ha : a∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun n=>C.degreeGateParameterVectorDepth τ n a t) atTop (𝓝 (M (clipTime a,clipTime t))) := by
  let x := (clipTime a,clipTime t)

  have hX (n : ℕ) : C.degreeGateParameterContinuousDepth τ n x=C.degreeGateParameterVectorDepth τ n a t := by
    dsimp [x]
    rw [clipTime_of_mem ha,clipTime_of_mem ht]
    rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hM.eventually (ball_mem_nhds M hε)] with n hn
  rw [dist_eq_norm,←hX]
  exact (degree_gate_parameter_vector_eval_norm (C.degreeGateParameterContinuousDepth τ n) M x).trans_lt
    (by simpa [Metric.mem_ball,dist_eq_norm] using hn)

theorem degree_gate_parameter_vector_limit_step (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a t : ℝ) (ha : a∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    M (clipTime a,clipTime t) =
      ∫ u in (0:ℝ)..t,C.degreeGateParameterField τ (a,M (clipTime a,clipTime u)) := by
  obtain ⟨R,hR,hBox⟩ := degree_gate_parameter_vector_box C τ
  obtain ⟨L,hL,hLip⟩ := degree_gate_smooth_field_on_box _ (degree_gate_parameter_field_contDiff C τ) R
  let F := fun u=>C.degreeGateParameterField τ (a,M (clipTime a,clipTime u))
  let X := C.degreeGateParameterVectorDepth τ
  let Fₙ := fun n u=>C.degreeGateParameterField τ (a,X n a u)
  have hMcont : Continuous (fun u=>M (clipTime a,clipTime u)) :=
    M.continuous.comp (continuous_const.prodMk continuous_clipTime)
  have hF : Continuous F := (degree_gate_parameter_field_contDiff C τ).continuous.comp
    (continuous_const.prodMk hMcont)
  have hFₙ : ∀ n,Continuous (Fₙ n) := fun n=>degree_gate_parameter_field_at_depth_continuous C τ n a
  have hD (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ‖M (clipTime a,clipTime u)‖≤R :=
    le_of_tendsto ((degree_gate_parameter_vector_eval_tendsto C τ M hM a u ha hu).norm)
      (Eventually.of_forall (fun n=>hBox n a ha u hu))
  have hSmall (n : ℕ) :
      ‖(∫ u in (0:ℝ)..t,Fₙ n u)-(∫ u in (0:ℝ)..t,F u)‖ ≤
        (L*‖C.degreeGateParameterContinuousDepth τ n-M‖)*t := by
    rw [←intervalIntegral.integral_sub ((hFₙ n).intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    have hS (u : ℝ) (hu : u∈Ι (0:ℝ) t) :
        ‖Fₙ n u-F u‖≤L*‖C.degreeGateParameterContinuousDepth τ n-M‖ := by
      have hu' : u∈Icc (0:ℝ) t := by simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hu
      have h1 : u∈Icc (0:ℝ) 1 := ⟨hu'.1,hu'.2.trans ht.2⟩
      have haR : ‖a‖≤R := by simpa only [Real.norm_eq_abs,abs_of_nonneg ha.1] using ha.2.trans hR
      have hp : (a,X n a u)∈closedBall (0:ℝ×DegreeGateJetState E T) R := by
        rw [mem_closedBall,dist_zero_right,Prod.norm_def]
        exact max_le haR (hBox n a ha u h1)
      have hq : (a,M (clipTime a,clipTime u))∈closedBall (0:ℝ×DegreeGateJetState E T) R := by
        rw [mem_closedBall,dist_zero_right,Prod.norm_def]
        exact max_le haR (hD u h1)
      have hB : ‖X n a u-M (clipTime a,clipTime u)‖≤‖C.degreeGateParameterContinuousDepth τ n-M‖ := by
        have H := degree_gate_parameter_vector_eval_norm (C.degreeGateParameterContinuousDepth τ n) M (clipTime a,clipTime u)
        convert H using 1
        rw [clipTime_of_mem ha,clipTime_of_mem h1]
        rfl
      refine (hLip _ hp _ hq).trans ?_
      rw [Prod.norm_def]
      simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left hB hL.le
    have H := intervalIntegral.norm_integral_le_of_norm_le_const hS
    simpa only [sub_zero,abs_of_nonneg ht.1] using H
  have hBound : Tendsto (fun n=>(L*‖C.degreeGateParameterContinuousDepth τ n-M‖)*t) atTop (𝓝 0) := by
    have H₀ : Tendsto (fun _ : ℕ=>M) atTop (𝓝 M) := tendsto_const_nhds
    have H := ((hM.sub H₀).norm.const_mul L).mul_const t
    simpa using H
  have hGoal : Tendsto (fun n=>∫ u in (0:ℝ)..t,Fₙ n u) atTop (𝓝 (∫ u in (0:ℝ)..t,F u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) hSmall hBound
  have hXlim := (degree_gate_parameter_vector_eval_tendsto C τ M hM a t ha ht).comp
    (tendsto_add_atTop_nat 1)
  have hX' : Tendsto (fun n=>∫ u in (0:ℝ)..t,Fₙ n u) atTop (𝓝 (M (clipTime a,clipTime t))) :=
    hXlim.congr (fun n=>degree_gate_parameter_vector_successor C τ n a t)
  exact tendsto_nhds_unique hX' hGoal

end
end JSP960.BookPrivateCavity
