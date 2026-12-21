module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateUniformLimits
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter Metric JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateParameterLimitAt (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (e : E) (q : T) (t : ℝ) : DegreeGateParameterJet :=
  ⟨fun a=>M (clipTime a,clipTime t) (e,q) 0,fun a=>M (clipTime a,clipTime t) (e,q) 1,
   fun a=>M (clipTime a,clipTime t) (e,q) 2,fun a=>M (clipTime a,clipTime t) (e,q) 3⟩

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_parameter_limit_joint (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (e : E) (q : T) : DegreeGateParameterJet.JointContinuous (degreeGateParameterLimitAt M e q) := by
  have hM := M.continuous.comp
    ((continuous_clipTime.comp continuous_fst).prodMk (continuous_clipTime.comp continuous_snd))
  have h (k : Fin 4) : Continuous (fun p : ℝ×ℝ=>M (clipTime p.1,clipTime p.2) (e,q) k) :=
    (continuous_apply k).comp ((continuous_apply (e,q)).comp hM)
  exact ⟨h 0,h 1,h 2,h 3⟩

theorem degree_gate_parameter_uniform_component (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (q : T) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (k : Fin 4) :
    TendstoUniformlyOn (fun n a=>(C.degreeGateParameterDepth τ n e q t).vec a k)
      (fun a=>M (clipTime a,clipTime t) (e,q) k) atTop (Icc (0:ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hM.eventually (ball_mem_nhds M hε)] with n hn a ha
  let D := C.degreeGateParameterContinuousDepth τ n
  let x := (clipTime a,clipTime t)
  have hD : dist D M<ε := Metric.mem_ball.mp hn
  have hP : ‖(D-M) x‖≤‖D-M‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mp le_rfl x
  have hq : ‖(D x-M x) (e,q) k‖≤‖D-M‖ :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg ((D x-M x) (e,q)))).mp le_rfl k).trans
      (((pi_norm_le_iff_of_nonneg (norm_nonneg (D x-M x))).mp le_rfl (e,q)).trans hP)
  rw [dist_eq_norm] at hD ⊢
  have hD' : D x (e,q) k=(C.degreeGateParameterDepth τ n e q t).vec a k := by
    dsimp [D,x]
    rw [clipTime_of_mem ha,clipTime_of_mem ht]
    rfl
  change ‖D x (e,q) k-M x (e,q) k‖≤‖D-M‖ at hq
  rw [hD'] at hq
  exact (by simpa [norm_sub_rev] using hq : _≤_).trans_lt hD

theorem degree_gate_parameter_limit_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (q : T) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (degreeGateParameterLimitAt M e q t).WellFormed (Ioo (0:ℝ) 1) := by
  let X := fun n=>C.degreeGateParameterDepth τ n e q t
  let J := degreeGateParameterLimitAt M e q t
  have h₀ : TendstoUniformlyOn (fun n=>(X n).v) J.v atTop (Icc (0:ℝ) 1) :=
    degree_gate_parameter_uniform_component C τ M hM e q t ht 0
  have h₁ : TendstoUniformlyOn (fun n=>(X n).d) J.d atTop (Icc (0:ℝ) 1) :=
    degree_gate_parameter_uniform_component C τ M hM e q t ht 1
  have h₂ : TendstoUniformlyOn (fun n=>(X n).dd) J.dd atTop (Icc (0:ℝ) 1) :=
    degree_gate_parameter_uniform_component C τ M hM e q t ht 2
  have h₃ : TendstoUniformlyOn (fun n=>(X n).ddd) J.ddd atTop (Icc (0:ℝ) 1) :=
    degree_gate_parameter_uniform_component C τ M hM e q t ht 3
  have hW (n : ℕ) := degree_gate_parameter_depth_wellFormed C τ n e q t ht.1
  intro a ha
  refine ⟨?_,?_,?_⟩
  · exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n=>(X n).v) isOpen_Ioo
      (h₁.mono Ioo_subset_Icc_self) (Eventually.of_forall (fun n b hb=>(hW n b hb).1))
      (fun b hb=>h₀.tendsto_at (Ioo_subset_Icc_self hb)) ha
  · exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n=>(X n).d) isOpen_Ioo
      (h₂.mono Ioo_subset_Icc_self) (Eventually.of_forall (fun n b hb=>(hW n b hb).2.1))
      (fun b hb=>h₁.tendsto_at (Ioo_subset_Icc_self hb)) ha
  · exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n=>(X n).dd) isOpen_Ioo
      (h₃.mono Ioo_subset_Icc_self) (Eventually.of_forall (fun n b hb=>(hW n b hb).2.2))
      (fun b hb=>h₂.tendsto_at (Ioo_subset_Icc_self hb)) ha

end
end JSP960.BookPrivateCavity
