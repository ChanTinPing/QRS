module

public import SATReverseHellingerPath
public import SATEnergyLeafMobius
@[expose] public section

/-! The input contract for the angular Hellinger theorem reduces to
the actual Möbius coefficients: positive denominators, endpoint
values in the unit interval, and its determinant. -/
noncomputable section
open Set MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

namespace LeafMobiusRead
variable (T : LeafMobius)

theorem derivative_eval (x : ℝ) (hx : T.den x≠0) : HasDerivAt T.eval (T.slope x) x := by
  have ha : HasDerivAt (fun u => T.a*u+T.b) T.a x := by
    change HasDerivAt (fun u => T.a*id u+T.b) T.a x
    simpa only [mul_one] using (((hasDerivAt_id x).const_mul T.a).add_const T.b)
  have hc : HasDerivAt T.den T.c x := by
    change HasDerivAt (fun u => T.c*id u+T.d) T.c x
    simpa only [mul_one] using (((hasDerivAt_id x).const_mul T.c).add_const T.d)
  have h := ha.div hc hx
  have he : T.slope x = (T.a*T.den x-(T.a*x+T.b)*T.c)/(T.den x)^2 := by
    unfold LeafMobius.slope LeafMobius.den
    ring
  rw [he]
  exact h

theorem eval_diff {x y : ℝ} (hx : T.den x≠0) (hy : T.den y≠0) :
    T.eval y - T.eval x = ((T.a*T.d-T.b*T.c)*(y-x))/(T.den x*T.den y) := by
  unfold LeafMobius.eval
  field_simp [hx,hy]
  unfold LeafMobius.den
  ring

theorem monotone_eval (hD : ∀ x∈Icc (0:ℝ) 1,0<T.den x)
    (hd : 0≤T.a*T.d-T.b*T.c) : MonotoneOn T.eval (Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [eval_diff T (hD x hx).ne' (hD y hy).ne']
  exact div_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) (mul_nonneg (hD x hx).le (hD y hy).le)

theorem antitone_eval (hD : ∀ x∈Icc (0:ℝ) 1,0<T.den x)
    (hd : T.a*T.d-T.b*T.c≤0) : AntitoneOn T.eval (Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_nonpos.mp
  rw [eval_diff T (hD x hx).ne' (hD y hy).ne']
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hxy)) (mul_nonneg (hD x hx).le (hD y hy).le)

theorem angleReady (hD : ∀ x∈Icc (0:ℝ) 1,0<T.den x)
    (h0 : T.eval 0∈Icc 0 1) (h1 : T.eval 1∈Icc 0 1) :
    ContinuousOn T.eval (Icc 0 1) ∧
      MapsTo T.eval (Icc 0 1) (Icc 0 1) ∧
      (MonotoneOn T.eval (Icc 0 1) ∨ AntitoneOn T.eval (Icc 0 1)) ∧
      ((∀ x∈Icc (0:ℝ) 1,T.eval x=T.eval 0) ∨
        ((∀ x∈Ioo (0:ℝ) 1,T.eval x∈Ioo 0 1) ∧ ContinuousOn T.slope (Icc 0 1))) := by
  have hc : ContinuousOn T.eval (Icc 0 1) :=
    fun x hx => (derivative_eval T x (hD x hx).ne').continuousAt.continuousWithinAt
  have hA : Continuous T.den := by unfold LeafMobius.den; fun_prop
  have hs : ContinuousOn T.slope (Icc 0 1) := by
    unfold LeafMobius.slope
    exact continuousOn_const.div (hA.continuousOn.pow 2) (fun x hx => (pow_pos (hD x hx) 2).ne')
  let v := T.a*T.d-T.b*T.c
  have hd0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hd1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨hc,?_⟩
  rcases lt_trichotomy v 0 with hn|hz|hp
  · have h := antitone_eval T hD hn.le
    refine ⟨fun x hx => ⟨h1.1.trans (h hx hd1 hx.2), (h hd0 hx hx.1).trans h0.2⟩,
      Or.inr h,Or.inr ⟨fun x hx => ?_,hs⟩⟩
    have hx' := Ioo_subset_Icc_self hx
    have H (x y : ℝ) (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) (hlt : x<y) :
        T.eval y<T.eval x := by
      apply sub_neg.mp
      rw [eval_diff T (hD x hx).ne' (hD y hy).ne']
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (sub_pos.mpr hlt))
        (mul_pos (hD x hx) (hD y hy))
    exact ⟨h1.1.trans_lt (H x 1 hx' hd1 hx.2),
      (H 0 x hd0 hx' hx.1).trans_le h0.2⟩
  · have h := monotone_eval T hD hz.ge
    refine ⟨fun x hx => ⟨h0.1.trans (h hd0 hx hx.1), (h hx hd1 hx.2).trans h1.2⟩,
      Or.inl h,Or.inl fun x hx => ?_⟩
    apply sub_eq_zero.mp
    rw [eval_diff T (hD 0 hd0).ne' (hD x hx).ne']
    change v=0 at hz
    simp [show T.a*T.d-T.b*T.c=0 from hz]
  · have h := monotone_eval T hD hp.le
    refine ⟨fun x hx => ⟨h0.1.trans (h hd0 hx hx.1), (h hx hd1 hx.2).trans h1.2⟩,
      Or.inl h,Or.inr ⟨fun x hx => ?_,hs⟩⟩
    have hx' := Ioo_subset_Icc_self hx
    have H (x y : ℝ) (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) (hlt : x<y) :
        T.eval x<T.eval y := by
      apply sub_pos.mp
      rw [eval_diff T (hD x hx).ne' (hD y hy).ne']
      exact div_pos (mul_pos hp (sub_pos.mpr hlt)) (mul_pos (hD x hx) (hD y hy))
    exact ⟨h0.1.trans_lt (H 0 x hd0 hx' hx.1),
      (H x 1 hx' hd1 hx.2).trans_le h1.2⟩

end LeafMobiusRead
#print axioms LeafMobiusRead.angleReady
end Response.SATModel.ReverseReport

