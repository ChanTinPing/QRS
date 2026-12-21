module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorBox
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter Metric JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateParameterContinuousDepth (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) : C(ClockWindow×ClockWindow,DegreeGateJetState E T) :=
  ⟨fun x=>C.degreeGateParameterVectorDepth τ n x.1 x.2,
    (degree_gate_parameter_vector_joint C τ n).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩

theorem degree_gate_parameter_factorial_depth (C : Catalog (E:=E) (T:=T)) (τ : T) :
    ∃ R≥(0:ℝ),∃ L>(0:ℝ),
      ∀ n,dist (C.degreeGateParameterContinuousDepth τ n) (C.degreeGateParameterContinuousDepth τ (n+1)) ≤
        (2*R)*L^n/(n.factorial:ℝ) := by
  obtain ⟨R,hR,hBox⟩ := degree_gate_parameter_vector_box C τ
  obtain ⟨L,hL,hLip⟩ := degree_gate_smooth_field_on_box _ (degree_gate_parameter_field_contDiff C τ) R
  let X := C.degreeGateParameterVectorDepth τ
  let F := fun a x=>C.degreeGateParameterField τ (a,x)
  have hInit (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖X 1 a t-X 0 a t‖≤2*R :=
    (norm_sub_le _ _).trans ((add_le_add (hBox 1 a ha t ht) (hBox 0 a ha t ht)).trans_eq (by ring))
  have hLi (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖F a (X (n+1) a t)-F a (X n a t)‖≤L*‖X (n+1) a t-X n a t‖ := by
    have hrad (j : ℕ) : (a,X j a t)∈closedBall (0:ℝ×DegreeGateJetState E T) R := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le (by simpa only [Real.norm_eq_abs,abs_of_nonneg ha.1] using ha.2.trans hR) (hBox j a ha t ht)
    have h := hLip (a,X (n+1) a t) (hrad (n+1)) (a,X n a t) (hrad n)
    simpa [F,Prod.norm_def,max_eq_right (norm_nonneg (X (n+1) a t-X n a t))] using h
  refine ⟨R,zero_le_one.trans hR,L,hL,fun n=>?_⟩
  have ht (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :=
    degree_gate_parameter_iterative_factorial (fun n _ t=>X n a t) (fun _=>F a) L (2*R)
      hL.le (by positivity) (fun _ _=>hInit a ha)
      (fun n _=>degree_gate_parameter_field_at_depth_continuous C τ n a)
      (fun n _=>hLi a ha n) (fun n _ t _=>degree_gate_parameter_vector_successor C τ n a t) n a ha
  rw [dist_comm,dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro x
  have h := ht x.1 x.1.2 x.2 x.2.2
  change ‖X (n+1) x.1 x.2-X n x.1 x.2‖≤_
  refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hU : (x.2:ℝ)^n≤1 := pow_le_one₀ x.2.2.1 x.2.2.2
  exact mul_le_of_le_one_right (by positivity) hU

theorem degree_gate_parameter_vector_limit (C : Catalog (E:=E) (T:=T)) (τ : T) :
    ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState E T),
      Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) := by
  obtain ⟨R,_,L,_,h⟩ := degree_gate_parameter_factorial_depth C τ
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_dist_le_of_summable _ h
  have H := (Real.summable_pow_div_factorial L).mul_left (2*R)
  simpa [div_eq_mul_inv,mul_assoc] using H

end
end JSP960.BookPrivateCavity
