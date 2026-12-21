module

public import SATTaggedCompact
public import SATTaggedOuter
@[expose] public section

/-! Validation target for the continuous envelope. The small interval
uses the explicit root tangent. On the remainder no smooth choice of
grid prices is required; only the existence of bounded prices matters. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT
open Response.ER (UnitInterval)
open Set Real MeasureTheory

theorem dust_price {Γ : ChannelLaw} (hc : Calibrated Response.SATModel.Boundary.prior Γ)
    {E : ℝ → ℝ → ℝ} (hE : Continuous (Function.uncurry E))
    {D e c : ℝ} (hd : 0 ≤ D)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, x ≤ c → ∀ y ∈ Icc (0:ℝ) 1, 1-x ≤ E (x^2) y + e)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, c ≤ x → ∃ L ∈ Icc (0:ℝ) D,
      ∀ y ∈ Icc (0:ℝ) 1, -e ≤ node E x y L) :
    (∫ u : Input, Frame.dust u ∂MidCut.law Γ) ≤
      (∫ u : Input, E u.1.val (√u.2.val) ∂MidCut.law Γ) + e := by
  let A (u : Input) := E u.1.val (√u.2.val)
  have hA : Continuous A :=
    hE.comp (show Continuous (fun u : Input => (u.1.val,√u.2.val)) by fun_prop)
  have hh := (compact_int hA : Integrable A (MidCut.law Γ))
  have he : (∫ u, A u + e ∂MidCut.law Γ) = (∫ u, A u ∂MidCut.law Γ) + e := by
    rw [integral_add hh (integrable_const _),integral_const,probReal_univ,one_smul]
  refine le_trans (dust_compact hc (hA.add continuous_const) hd ?_) he.le
  intro v hp
  let x := √v.val
  have hx : 0 < x := sqrt_pos_of_pos hp
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.le,sqrt_le_one.mpr v.property.2⟩
  have hv : x^2 = v.val := sq_sqrt v.property.1
  have H : 1/x ≤ invValue v := by
    rw [invValue,← hv,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hx.le,hx'.2])
  have hy (u : UnitInterval) : √u.val ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _,sqrt_le_one.mpr u.property.2⟩
  rcases le_total x c with h|h
  · refine ⟨1/(2*v.val)-1/x,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [H,hd,(by positivity : 0 ≤ 1/(2*v.val))]
    · have ht : 1/(2*v.val) ≤ invValue v := by
        rw [invValue,← hv,← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [sq_nonneg x])
      linarith only [ht,hd,(by positivity : 0 ≤ 1/x)]
    intro u
    have hw := (small_slope (y := √u.val) hx).trans
      (add_le_add (hs x hx' h _ (hy u)) (le_refl _))
    rw [hv,sq_sqrt u.property.1] at hw
    exact hw
  obtain ⟨L,hL,h₀⟩ := hl x hx' h
  refine ⟨L-1/x,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [H,hd,hL.1]
  · linarith only [hL.2,invValue_nonneg v,(by positivity : 0 ≤ 1/x)]
  intro u
  have hw := to_dust hx (h₀ _ (hy u))
  rw [hv,sq_sqrt u.property.1] at hw
  exact hw

#print axioms dust_price
end Response.SATSign.Tagged