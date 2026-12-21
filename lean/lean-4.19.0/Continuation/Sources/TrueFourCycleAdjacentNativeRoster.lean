module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentWedgeKeys
public import TrueFourCycleAdjacentNativeIdentification
public import TrueFourCycleOpenWedgeActualTransfer
public import TrueFourCycleAdjacentGroupedBridge
@[expose] public section

/-! The complete deterministic wedge roster is inside the expected
absolute error, without an additional sum over the fourth label. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped BigOperators Topology
noncomputable section

local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def nativeAdjacentEffectiveByKey {n : ℕ} (w : AdjacentWedgeKey n)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeOpenWedgeEffectiveAtPrefix n w.triangle w.v.val w.a.val w.c.val w.roots (fun _=>1) h

set_option maxHeartbeats 3500000 in
theorem eventually_native_adjacent_roster_annealed :
    ∀ᶠ n : ℕ in atTop,
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      mean Q (fun h=>∑ w : AdjacentWedgeKey n,
        |nativeAdjacentTrueByKey w h-nativeAdjacentEffectiveByKey w h|)≤
          24*(n:ℝ)^(5/4:ℝ)+6*(n:ℝ) := by
  filter_upwards [eventually_genuine_open_wedge_to_effective_actual_roster (2:ℝ),
    eventually_ge_atTop (1:ℕ)] with n hN hn
  intro Q
  have hPos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let ε : ℝ := 24*(n:ℝ)^(-7/4:ℝ)+6*(n:ℝ)^(-2:ℝ)
  have hEach (w : AdjacentWedgeKey n) : mean Q (fun h=>
      |nativeAdjacentTrueByKey w h-nativeAdjacentEffectiveByKey w h|)≤ε := by
    have hb : (edge w.a.val w.c.val).2<n :=
      (max_lt_iff.mpr ⟨w.a.isLt,w.c.isLt⟩)
    exact hN w.triangle w.v.val w.a.val w.c.val
      (fun h=>w.property.1 (Fin.ext h)) (fun h=>w.property.2.1 (Fin.ext h))
      (fun h=>w.property.2.2 (Fin.ext h)) w.triangle_verts hb w.roots w.roots_injective
      rfl rfl rfl (fun _=>1) (fun _=>le_rfl)
  have hA := adjacent_annealed_roster_transfer Q
    (fun h w=>nativeAdjacentTrueByKey w h) (fun h w=>nativeAdjacentEffectiveByKey w h) ε hEach
  have hCard : (Fintype.card (AdjacentWedgeKey n):ℝ)≤(n:ℝ)^3 := by
    exact_mod_cast adjacent_wedge_key_card n
  have hε : 0 ≤ ε := by unfold ε; positivity
  refine hA.trans ((mul_le_mul_of_nonneg_right hCard hε).trans_eq ?_)
  have h53 : (n:ℝ)^3*(n:ℝ)^(-7/4:ℝ)=(n:ℝ)^(5/4:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hPos]
    norm_num
  have h1 : (n:ℝ)^3*(n:ℝ)^(-2:ℝ)=(n:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hPos]
    norm_num
  calc
    (n:ℝ)^3*ε = 24*((n:ℝ)^3*(n:ℝ)^(-7/4:ℝ))+6*((n:ℝ)^3*(n:ℝ)^(-2:ℝ)) := by unfold ε; ring
    _ = _ := by rw [h53,h1]

end
end JSP960.TrueFourCycle
