import Response.ER.Density
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {a b : ℝ}

theorem continuous_box (hk : 2 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b) :
    Continuous (fun p : Icc a b × Law => phi k p.1 p.2) := by
  have hb := ha.trans hab
  unfold phi
  refine Continuous.sub (continuous_tsum (fun n => Continuous.mul ?_
    ((continuous_vertex hk n).comp continuous_snd))
    (((mass_mean hb).summable.mul_right (-log (1-1/(k:ℝ)))).mul_left (exp b)) ?_)
    (Continuous.mul (by fun_prop) ((continuous_edge hk).comp continuous_snd))
  · unfold poissonMass; fun_prop
  intro n p
  have hx := ha.trans p.1.property.1
  apply (vertex_control hk hx n p.2).trans
  rw [← mul_assoc,← mul_assoc]
  have hc : 0 ≤ -log (1-1/(k:ℝ)) :=
    neg_nonneg.mpr (log_nonpos (base_pos hk).le (sub_le_self _ (by positivity)))
  apply mul_le_mul_of_nonneg_right _ hc
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold poissonMass
  rw [← mul_div_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (pow_nonneg hx n)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans (pow_le_pow_left₀ hx p.1.property.2 n)

theorem lower_nearby {f : ℝ → ℝ} {x c : ℝ} (hf : HasDerivAt f c x) (hc : c < 0)
    (hx : x < b) : ∃ y ∈ Ioo x b, f y < f x := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE x)
  obtain ⟨y,hy,hy',hy''⟩ := ((h.eventually (gt_mem_nhds hc)).and
    ((eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hx)))).exists
  rw [slope_def_field] at hy
  have hp : 0 < y - x := sub_pos.mpr hy'
  exact ⟨y,⟨hy',hy''⟩,sub_neg.mp (neg_of_div_neg_left hy hp.le)⟩

/-- Once a test is negative it cannot be followed by a density at which
all tests are nonnegative. No regularity of the minimizer is assumed. -/
theorem no_earlier_negative (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hb : ∀ Q, 0 ≤ phi k b Q) (P : Law) : 0 ≤ phi k a P := by
  by_contra! hp
  have hb' := ha.trans hab
  let ε := -phi k a P / (2*b)
  have he : 0 < ε := by exact div_pos (neg_pos.mpr hp) (by positivity)
  have heq : ε * b = -phi k a P / 2 := by unfold ε; field_simp
  let F (p : Icc a b × Law) := phi k p.1 p.2 - ε * p.1
  have hF : Continuous F := (continuous_box hk ha.le hab.le).sub (by fun_prop)
  let z : Icc a b := ⟨a,le_rfl,hab.le⟩
  obtain ⟨⟨x,Q⟩,_,hm⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Icc a b × Law)).Nonempty from ⟨(z,P),mem_univ _⟩) hF.continuousOn
  have hQ (y : Icc a b) (R : Law) :
      phi k x Q - ε * x ≤ phi k y R - ε * y := hm (mem_univ (y,R))
  have hx : 0 < x.val := ha.trans_le x.property.1
  have hxb : x.val < b := by
    apply lt_of_le_of_ne x.property.2
    intro h
    have h' : phi k x Q - ε * x ≤ phi k a P - ε * a := hQ z P
    rw [h] at h'
    linarith [hb Q,mul_pos he ha]
  have hf := minimizing_fixed hk hx Q (fun R => (sub_le_sub_iff_right _).mp (hQ x R))
  have hd := (density_derivative hk hx Q).sub ((hasDerivAt_id' x.val).const_mul ε)
  rw [← hf] at hd
  have hen : 0 ≤ energy k Q Q := le_trans (by positivity) (energy_lower hk Q)
  obtain ⟨y,hy,h⟩ := lower_nearby hd (by linarith) hxb
  exact h.not_ge (hQ ⟨y,x.property.1.trans hy.1.le,hy.2.le⟩ Q)
end Response.ER
