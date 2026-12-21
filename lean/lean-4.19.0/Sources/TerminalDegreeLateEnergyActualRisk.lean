module

public import BookPrivateCavitySameMStaticPositiveT4Finish
public import TerminalDegreeLateEnergyTwoRoot
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open IntegerCut OffPathEnvelope SpreadFromGuard PrefixMixture PrefixExpectation WitnessMass
open scoped Topology Classical
noncomputable section

def lateDegreeActualTemplateRisk {v : ℕ} (q : ℝ) (n : ℕ) (F : Finset Edge) (labels : Fin v→ℕ) (G : Graph) :=
  t4Risk F (univ.image labels) labels (t4Depth q n) n ⌊2*lowerCommonD n⌋₊ (lowerCommonD n) G

set_option maxHeartbeats 1000000 in
theorem late_degree_actual_single_template_risk {a : ℝ} (ha : 0<a) (q : ℝ) (hq : 0≤q)
    (k v : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k→∀ (labels : Fin v→ℕ),
      prefixValue (physicalCompleteOffers n) (t4ActualGood n a) (lateDegreeActualTemplateRisk q n F labels)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n)≤t4CutError a q k v n := by
  have hLimit := (t4_cut_spread_limit ha q hq k).1
  filter_upwards [hLimit,eventually_ge_atTop (12:ℕ)] with n hLoss hn
  intro F hF labels
  let x := (n:ℝ)
  let H := lowerCommonSteps n
  let m₀ := lowerCommonM₀ n
  let m := m₀-3*(H:ℝ)
  let p := t4CutP n
  let Y := x^(2*sharedCutEta)
  let δ := x^(-a)
  let D := lowerCommonD n
  let B := ⌊2*D⌋₊
  let d := t4Depth q n
  let cap := k+6*d+1
  let S := t4CutS a q k n
  let U := univ.image labels
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hCorr := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<m := (div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)).trans_le hCorr.1
  have hY0 : 0<Y := Real.rpow_pos_of_pos hx _
  have hDc : D=wheelCutDensity n m₀ H := by
    dsimp [D,m₀,H]
    rw [lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
  have hD0 : 0<D := by rw [hDc]; exact hY0.trans_le hCorr.2.2.1
  have hDhi : D≤x := hDc.symm ▸ hCorr.2.2.2
  have hDcal : D=x*p^2 := by rw [hDc]; rfl
  have hp : 0≤p := by
    change 0≤m/m₀
    exact div_nonneg hm.le (hm.le.trans hCorr.2.1)
  have hδ0 : 0≤δ := by positivity
  have hS0 : 0≤S := Real.exp_nonneg _
  have hSpread := uniform_spread_from_tracking (physicalCompleteOffers n) (t4ActualGood n a)
    (physicalCompleteGraph n) cap H m₀ Y δ hm hY0 hδ0 hLoss
    (fun i Z hZ=>t4_actual_good_rows n hn a i Z hZ)
  have hTail := t4_depth_collision_tail q hq (by omega : 3≤n) hD0 hDhi
    (Nat.floor_le (by positivity : 0≤2*D))
  have hBudget := t4_risk_prefix_bound (physicalCompleteOffers n) (t4ActualGood n a)
    H (physicalCompleteGraph n) F U labels d n B D p S hD0 hp hS0 hDcal
    (fun J hJ=>hSpread J (by dsimp [cap]; simpa [hF] using hJ))
  dsimp only at hBudget
  unfold lateDegreeActualTemplateRisk
  refine hBudget.trans ?_
  unfold t4CutError
  dsimp only
  rw [hF]
  have hTail' : 2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)≤x^(-q) := by
    rw [←mul_assoc]
    exact hTail
  have hv : (U.card:ℝ)≤v := by exact_mod_cast ((card_image_le : U.card≤(univ : Finset (Fin v)).card).trans (by simp))
  change (k:ℝ)^2*(2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)*S*p^k+
    S*p^(k+1)*((U.card:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale D)^27))≤_
  have hv' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) U.card) hv 2
  gcongr

#print axioms late_degree_actual_single_template_risk
end
end JSP960.BookPrivateCavity.SameM
