module

public import Response.SATModel.Ramp
public import Response.SATModel.Solid
public import Response.SATModel.Fitted
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/-- The only remaining approximation for the seed concerns the single
central Poisson law, not a family of unknown fixed points. -/
abbrev Accurate := Fidelity central trial surrogate

theorem true_cap : SAT.Regular (updateLaw (arm central trial)) ∧
    invMoment (updateLaw (arm central trial)) ≤ 5 := by
  have hr := rates_band central_rates
  have hd := (pad_pos hr).le
  obtain ⟨hs,h⟩ := update_cost (trial_alive.compound hd)
  refine ⟨hs,?_⟩
  have hh : reciprocal (arm central trial) = exp (central*(reciprocal trial-1)) :=
    (arm_inverse trial_alive hd).2
  rw [h,hh,arm_moment hd,sub_mul,one_mul,←exp_add]
  have he : central*(reciprocal trial - 1)+central*(moment trial 1 - 1) ≤ log 2 + log 2 := by
    have hb : reciprocal trial+moment trial 1 ≤ 2.2 :=
      by linarith only [pilot_cap.1,pilot_cap.2.2.1]
    linarith only [mul_le_mul_of_nonneg_left hb hd,hr.2,log_two_gt_d9]
  have ha := Real.exp_le_exp.mpr he
  rw [exp_add (log 2),exp_log (by norm_num)] at ha
  linarith only [ha,exp_pos (central*(moment trial 1-1))]

theorem accurate_residual (he : Accurate) :
    ‖spectrum (warning (updateLaw (arm central trial))) - spectrum trial‖ ≤
      0.000000000034 := by
  have ha := trial_alive.compound (pad_pos (rates_band central_rates)).le
  have ht : updateLaw (arm central trial) ∈ Box :=
    ⟨regular_room (room_of_fit ha he),true_cap⟩
  have hs : updateLaw surrogate ∈ Box :=
    ⟨regular_room (room_of_fit surrogate_alive (by rw [sub_self,norm_zero];norm_num)),
      surrogate_cap⟩
  have h := (square_bound hs ht).trans (mul_le_mul_of_nonneg_left
    ((chart_bound _).trans (mul_le_mul_of_nonneg_left (on_output ha he) (by norm_num)))
    (by norm_num))
  unfold movement at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h solid).trans (by norm_num))

theorem seed (he : Accurate) {d : ℝ} (hd : d ∈ Rates) : Seed d (adjusted d) := by
  have ha := trial_alive.compound (pad_pos (rates_band central_rates)).le
  have hr := room_of_fit ha he
  refine ⟨adjusted_alive d,?_,?_,?_⟩ <;> rw [arm_adjust hd]
  · exact ⟨regular_room hr,true_cap⟩
  · exact hr
  · unfold movement
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spectrum trial) _).trans
      ((add_le_add (accurate_residual he) ((norm_sub_rev _ _).le.trans
        (ramp_cost hd))).trans (by norm_num))

def Interior : Prop :=
  ∀ P ∈ Box, ‖spectrum (warning P)-spectrum trial‖ ≤ 0.00000109

theorem screened (he : Accurate) (hc : Interior) {d : ℝ} (hd : d ∈ Rates) :
    Screen d := by
  refine screen_from_face (rates_band hd) (adjusted_alive d) surrogate_alive fitted ?_ ?_
  · intro P hp
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spectrum trial) _).trans
      ((add_le_add (hc P hp) ((norm_sub_rev _ _).le.trans
        (ramp_cost hd))).trans (by norm_num))
  unfold Fidelity
  rw [arm_adjust hd]
  exact he

#print axioms true_cap
#print axioms seed
#print axioms screened
end Response.SATModel.Field.Mesh
