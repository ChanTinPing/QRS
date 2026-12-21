module

public import Response.ER.Density
@[expose] public section
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {a b : ℝ}

theorem continuous_box (hk : 2 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b) :
    Continuous (fun p : Icc a b × Law => phi k p.1 p.2) := by
  have hb := ha.trans hab
  have hdens : Continuous (fun p : Icc a b × Law => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hmass (n : ℕ) : Continuous (fun p : Icc a b × Law => poissonMass p.1 n) := by
    unfold poissonMass
    exact ((continuous_exp.comp hdens.neg).mul (hdens.pow n)).div_const _
  unfold phi
  refine Continuous.sub (continuous_tsum (fun n => (hmass n).mul
    ((continuous_vertex hk n).comp continuous_snd))
    (((mass_mean hb).summable.mul_right (-log (1-1/(k:ℝ)))).mul_left (exp b)) ?_)
    ((hdens.div_const 2).mul ((continuous_edge hk).comp continuous_snd))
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

private theorem early_exists_min (B : Type) [TopologicalSpace B] [CompactSpace B]
    (f : B → ℝ) (hf : Continuous f) (p : B) :
    ∃ b : B, ∀ t : B, f b ≤ f t := by
  have hC : IsCompact (Set.univ : Set B) := isCompact_univ
  have hN : (Set.univ : Set B).Nonempty := ⟨p, Set.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := hC.exists_isMinOn (f := f) hN hf.continuousOn
  exact ⟨b, fun t => hb (Set.mem_univ t)⟩

private theorem early_argmin (hk : 2 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b)
    (ε : ℝ) (z : Icc a b) (P : Law) :
    ∃ (x : Icc a b) (Q : Law), ∀ (y : Icc a b) (R : Law),
      phi k x Q - ε * x ≤ phi k y R - ε * y := by
  let F (p : Icc a b × Law) := phi k p.1 p.2 - ε * p.1
  have hlin : Continuous (fun p : Icc a b × Law => ε * (p.1 : ℝ)) :=
    continuous_const.mul (continuous_subtypeVal.comp continuous_fst)
  have hF : Continuous F := (continuous_box hk ha hab).sub hlin
  obtain ⟨⟨x,Q⟩, hm⟩ := early_exists_min (Icc a b × Law) F hF (z,P)
  refine ⟨x, Q, fun y R => ?_⟩
  change F (x,Q) ≤ F (y,R)
  exact hm (y,R)

private theorem early_argmin_at_right (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (x : Icc a b) (hx : 0 < x.val) (Q : Law)
    (hQ : ∀ (y : Icc a b) (R : Law), phi k x Q - ε * x ≤ phi k y R - ε * y) :
    x.val = b := by
  by_contra! hne
  have hxb : x.val < b := lt_of_le_of_ne x.property.2 hne
  have hmin (R : Law) : phi k x.val Q ≤ phi k x.val R :=
    (sub_le_sub_iff_right (ε * x.val)).mp (hQ x R)
  have hf := minimizing_fixed hk hx Q hmin
  have hd := (density_derivative hk hx Q).sub ((hasDerivAt_id' x.val).const_mul ε)
  rw [← hf] at hd
  have hen : 0 ≤ energy k Q Q := le_trans (by positivity) (energy_lower hk Q)
  obtain ⟨y,hy,h⟩ := lower_nearby hd (by linarith only [hen, he]) hxb
  exact h.not_ge (hQ ⟨y, x.property.1.trans hy.1.le, hy.2.le⟩ Q)

/-- Once a test is negative it cannot be followed by a density at which
all tests are nonnegative. No regularity of the minimizer is assumed. -/
theorem no_earlier_negative (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hb : ∀ Q, 0 ≤ phi k b Q) (P : Law) : 0 ≤ phi k a P := by
  by_contra! hp
  have hb' := ha.trans hab
  let ε := -phi k a P / (2*b)
  have he : 0 < ε := by exact div_pos (neg_pos.mpr hp) (by positivity)
  have heq : ε * b = -phi k a P / 2 := by unfold ε; field_simp
  let z : Icc a b := ⟨a,le_rfl,hab.le⟩
  obtain ⟨x,Q,hQ⟩ := early_argmin hk ha.le hab.le ε z P
  have hx : 0 < x.val := ha.trans_le x.property.1
  have h := early_argmin_at_right hk he x hx Q hQ
  have hh := hQ z P
  rw [h] at hh
  change phi k b Q - ε * b ≤ phi k a P - ε * a at hh
  linarith only [hh, hb Q, hp, mul_pos he ha, heq]
end Response.ER
