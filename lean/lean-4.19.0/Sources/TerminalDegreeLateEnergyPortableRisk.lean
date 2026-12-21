module

public import TerminalDegreeLateEnergyActualRisk
public import TerminalDegreeLateEnergyPortableSpread
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open IntegerCut OffPathEnvelope SpreadFromGuard PrefixMixture PrefixExpectation WitnessMass
open scoped Topology Classical
noncomputable section

theorem t4_arbitrary_cut_good_rows {η : ℝ} (hη : 0≤η) (hη1 : η≤1/2) (n : ℕ) (hn : 12≤n) (a : ℝ) (i : ℕ) (G : Graph)
    (hi : i≤actualCut η n) (hG : CompleteAcceptedAt n i G)
    (hR : ∀ e∈G.toFinset,
      |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-
          wheelCutDensity n (lowerCommonM₀ n) i|≤
        (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) i) :
    G.Nodup ∧ (G.toFinset.card:ℝ)=lowerCommonM₀ n-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
    ∃ Y : ℝ, (n:ℝ)^(2*η)≤Y ∧
      ∀ e∈G, (1-(n:ℝ)^(-a))*Y≤((trackingWedges (physicalCompleteOffers n) G e).card:ℝ) ∧
      ((trackingWedges (physicalCompleteOffers n) G e).card:ℝ)≤(1+(n:ℝ)^(-a))*Y := by
  obtain ⟨hND,hMass,hGeo⟩ := complete_accepted_geometry hG
  have hGeom := wheel_integerCut_corridor hn hη hη1 i hi
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hGeom
  have hM : 0<lowerCommonM₀ n-3*(i:ℝ) :=
    (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _) (by norm_num) : (0:ℝ)<(n:ℝ)^(3/2+η)/4).trans_le hGeom.1
  refine ⟨hND,hMass,Finset.card_pos.mp (by have hm' : (0:ℝ)<G.toFinset.card := hMass.symm ▸ hM; exact_mod_cast hm'),wheelCutDensity n (lowerCommonM₀ n) i,hGeom.2.2.1,?_⟩
  intro e he
  have hh := abs_le.mp (hR e (List.mem_toFinset.mpr he))
  rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking] at hh
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

def lateDegreePortableSpread (η a q : ℝ) (k n : ℕ) : ℝ :=
  uniformSpreadMultiplier (k+6*t4Depth q n+1) (actualCut η n)
    ((n:ℝ)^(2*η)) ((n:ℝ)^(-a)) (lowerCommonM₀ n)

def lateDegreePortableError (η a q : ℝ) (k v n : ℕ) : ℝ :=
  let p := actualFraction η n
  let D := actualCodegreeTarget η n
  let S := lateDegreePortableSpread η a q k n
  let C := (v:ℝ)^2 + (16*((v:ℝ)+4))/((3:ℝ)/4)^2*(scale D)^27
  (k:ℝ)^2*((n:ℝ)^(-q)*S*p^k+S*p^(k+1)*C)

def lateDegreePortableTemplateRisk {v : ℕ} (η q : ℝ) (n : ℕ)
    (F : Finset Edge) (labels : Fin v→ℕ) (G : Graph) :=
  let D := actualCodegreeTarget η n
  t4Risk F (univ.image labels) labels (t4Depth q n) n ⌊2*D⌋₊ D G
set_option maxHeartbeats 1000000 in
theorem late_degree_portable_single_template_risk {η a : ℝ} (hη : 0<η)
    (hη1 : η≤1/2) (ha : 0<a) (q : ℝ) (hq : 0≤q) (k v : ℕ)
    (good : ℕ→ℕ→Graph→Prop)
    (hGood : ∀ n i G, good n i G →
      i≤actualCut η n ∧ CompleteAcceptedAt n i G ∧
      ∀ e∈G.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-
          wheelCutDensity n (lowerCommonM₀ n) i|≤
        (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) i) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k→∀ (labels : Fin v→ℕ),
      prefixValue (physicalCompleteOffers n) (good n) (lateDegreePortableTemplateRisk η q n F labels)
        (actualCut η n) 0 (physicalCompleteGraph n)≤lateDegreePortableError η a q k v n := by
  have hLimit := (t4_arbitrary_cut_spread_limit ha hη hη1 q hq k).1
  filter_upwards [hLimit,eventually_ge_atTop (12:ℕ)] with n hLoss hn
  intro F hF labels
  let x := (n:ℝ)
  let H := actualCut η n
  let m₀ := lowerCommonM₀ n
  let m := m₀-3*(H:ℝ)
  let p := actualFraction η n
  let Y := x^(2*η)
  let δ := x^(-a)
  let D := actualCodegreeTarget η n
  let B := ⌊2*D⌋₊
  let d := t4Depth q n
  let cap := k+6*d+1
  let S := lateDegreePortableSpread η a q k n
  let U := univ.image labels
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hCorr := wheel_integerCut_corridor hn hη.le hη1 H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<m := (div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)).trans_le hCorr.1
  have hY0 : 0<Y := Real.rpow_pos_of_pos hx _
  have hDc : D=wheelCutDensity n m₀ H := by
    rfl
  have hD0 : 0<D := by rw [hDc]; exact hY0.trans_le hCorr.2.2.1
  have hDhi : D≤x := hDc.symm ▸ hCorr.2.2.2
  have hDcal : D=x*p^2 := by rw [hDc]; rfl
  have hp : 0≤p := by
    change 0≤m/m₀
    exact div_nonneg hm.le (hm.le.trans hCorr.2.1)
  have hδ0 : 0≤δ := by positivity
  have hS0 : 0≤S := Real.exp_nonneg _
  have hSpread := uniform_spread_from_tracking (physicalCompleteOffers n) (good n)
    (physicalCompleteGraph n) cap H m₀ Y δ hm hY0 hδ0 hLoss
    (fun i Z hZ=>by
      obtain ⟨hi,hG,hRows⟩ := hGood n i Z hZ
      exact t4_arbitrary_cut_good_rows hη.le hη1 n hn a i Z hi hG hRows)
  have hTail := t4_depth_collision_tail q hq (by omega : 3≤n) hD0 hDhi
    (Nat.floor_le (by positivity : 0≤2*D))
  have hBudget := t4_risk_prefix_bound (physicalCompleteOffers n) (good n)
    H (physicalCompleteGraph n) F U labels d n B D p S hD0 hp hS0 hDcal
    (fun J hJ=>hSpread J (by dsimp [cap]; simpa [hF] using hJ))
  dsimp only at hBudget
  unfold lateDegreePortableTemplateRisk
  refine hBudget.trans ?_
  unfold lateDegreePortableError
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

#print axioms late_degree_portable_single_template_risk
end
end JSP960.BookPrivateCavity.SameM
