module

public import Response.SATModel.Direction
@[expose] public section

/-!
# From directional tests to tangents on a segment

Only real-valued derivatives are needed. A fixed continuous bound can
be passed through a dense span even though the point picked by the
mean value theorem need not be the same for two probes.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open scoped RealInnerProductSpace Topology

section Weak
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {g : ℝ → E} {k : ℝ → E →L[ℝ] ℝ} {L : E → ℝ}

theorem weak_step (hd : DenseRange (Bridge.combine v))
    (hc : ∀ i, Whole fun t => ⟪g t,v i⟫)
    (ht : ∀ i t, t ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (fun r => ⟪g r,v i⟫) (k t (v i)) t)
    (hl : Continuous L) (he : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z, k t z ≤ L z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (z : E) :
    ⟪g b - g a,z⟫ ≤ L z * (b-a) := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  refine hd.induction_on z (p := fun x => ⟪g b - g a,x⟫ ≤ L x * (b-a))
    (isClosed_le (by fun_prop) (hl.mul continuous_const)) ?_
  intro w
  let u := Bridge.combine v w
  have hf : ContinuousOn (fun t => ⟪g t,u⟫) (Set.Icc a b) := by
    apply ContinuousOn.mono (s := Set.Icc (0:ℝ) 1) _ (Set.Icc_subset_Icc ha hb)
    simp only [u,Finsupp.linearCombination_apply,Finsupp.sum,
      inner_sum,real_inner_smul_right]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hc i)
  have hg (t : ℝ) (hr : t ∈ Set.Ioo a b) :
      HasDerivAt (fun t => ⟪g t,u⟫) (k t u) t := by
    have hr' := Set.Ioo_subset_Ioo ha hb hr
    simp only [u,Finsupp.linearCombination_apply,Finsupp.sum,
      inner_sum,real_inner_smul_right,map_sum,map_smul,smul_eq_mul]
    exact HasDerivAt.fun_sum (A := fun i t => w i * ⟪g t,v i⟫)
      fun i _ => (ht i _ hr').const_mul _
  obtain ⟨r,hr,hk⟩ := exists_hasDerivAt_eq_slope _ _ h hf hg
  rw [inner_sub_left]
  exact ((eq_div_iff (sub_pos.mpr h).ne').mp hk).symm.trans_le
    (mul_le_mul_of_nonneg_right (he r (Set.Ioo_subset_Ioo ha hb hr) u) (sub_nonneg.mpr h.le))

end Weak

variable {P Q : Law} {d t : ℝ}

theorem response_step (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    {L : Space → ℝ} (hl : Continuous L)
    (he : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z,
      responseForm d (blend P Q t) z (movement P Q) ≤ L z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (z : Space) :
    ⟪state d (blend P Q b) - state d (blend P Q a),z⟫ ≤ d * L z * (b-a) := by
  apply weak_step (g := fun r => state d (blend P Q r))
    (k := fun r => d • ((responseForm d (blend P Q r)).flip (movement P Q)))
    (L := fun x => d * L x) dense_atoms (probe_whole hp hq hd)
    (fun p t ht => probe_change hp hq hd ht p) (continuous_const.mul hl) _ ha hb hab
  intro t ht x
  exact mul_le_mul_of_nonneg_left (he _ ht x) hd

theorem state_near (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) :
    ‖state d Q - state d P‖ ≤ d * ‖movement P Q‖ := by
  have h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z,
      responseForm d (blend P Q t) z (movement P Q) ≤ ‖z‖ * ‖movement P Q‖ := by
    intro r _ z
    apply (le_abs_self _).trans
    exact (response_tested (hp.blend_all hq r).1 hd).passive.abs z _
  have hh := response_step hp hq hd (L := fun x => ‖x‖ * ‖movement P Q‖)
    (by fun_prop) h le_rfl le_rfl zero_le_one (state d Q - state d P)
  rw [blend_one,blend_zero,real_inner_self_eq_norm_sq,sub_zero,mul_one] at hh
  rcases (norm_nonneg (state d Q - state d P)).eq_or_lt with he|he
  · rw [← he]; positivity
  exact le_of_mul_le_mul_left (by linarith only [hh]) he

theorem state_along (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ⟪state d (blend P Q a),movement P Q⟫ ≤ ⟪state d (blend P Q b),movement P Q⟫ := by
  let w := movement P Q
  let L := fun x : Space => ‖x + w‖ * ‖w‖
  have h (r : ℝ) (_ : r ∈ Set.Ioo (0:ℝ) 1) (z : Space) :
      responseForm d (blend P Q r) z w ≤ L z := by
    have hk : Passive (responseForm d (blend P Q r)) :=
      (response_tested (hp.blend_all hq r).1 hd).passive
    have hh := (le_abs_self _).trans (hk.abs (z+w) w)
    rw [map_add,add_apply] at hh
    exact le_trans (le_add_of_nonneg_right (hk.pos _)) hh
  have hh := response_step hp hq hd (L := L) (by unfold L; fun_prop) h ha hb hab (-w)
  simp only [L,neg_add_cancel,norm_zero,zero_mul,mul_zero,inner_neg_right,inner_sub_left] at hh
  exact sub_nonneg.mp (neg_nonpos.mp hh)

theorem ledger_tangents (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) :
    2*d * ⟪state d P,movement P Q⟫ ≤ ledger d Q - ledger d P ∧
    ledger d Q - ledger d P ≤ 2*d * ⟪state d Q,movement P Q⟫ := by
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (ledger_whole hp hq hd) (fun _ ht => ledger_change hp hq hd ht)
  rw [blend_zero,blend_one,sub_zero,div_one] at h
  rw [←h]
  have h₁ := state_along hp hq hd le_rfl hr.2.le hr.1.le
  have h₂ := state_along hp hq hd hr.1.le le_rfl hr.2.le
  rw [blend_zero] at h₁
  rw [blend_one] at h₂
  exact ⟨mul_le_mul_of_nonneg_left h₁ (by positivity),mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

#print axioms weak_step
#print axioms state_near
#print axioms ledger_tangents
end Response.SATModel.Field
