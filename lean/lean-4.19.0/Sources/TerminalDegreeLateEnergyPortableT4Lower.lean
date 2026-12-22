module

public import TerminalDegreeLateEnergyPortableRisk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Catalog WitnessMass OffPathEnvelope FirstMoment PrefixMixture PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem t4_portable_guarded_seed_lower {η : ℝ} (hη : 0<η) (hη1 : η≤1/2) (n : ℕ) (hn : 12≤n) (a : ℝ)
    (F : Finset Edge) (hF : ∀ e∈F,e∈physicalCompleteGraph n)
    (hδ : (n:ℝ)^(-a)<1)
    (good : ℕ→Graph→Prop)
    (hGood : ∀ i G, good i G → i≤actualCut η n ∧ CompleteAcceptedAt n i G ∧
      ∀ e∈G.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-
          wheelCutDensity n (lowerCommonM₀ n) i| ≤
          (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) i)
    (ρ : ℝ)
    (hPass : 1-ρ≤guardedSeedSurvival (physicalCompleteOffers n) ∅
      good (actualCut η n) 0 (physicalCompleteGraph n)) :
    let m₀ := lowerCommonM₀ n
    let H := actualCut η n
    let m := m₀-3*(H:ℝ)
    let p := m/m₀
    let δ := (n:ℝ)^(-a)
    let β := (F.card:ℝ)*((1+δ)/(1-δ))
    let b := 3*β/m
    b<1 →
    p^(β/(1-b))-ρ ≤ guardedSeedSurvival (physicalCompleteOffers n) F
      good H 0 (physicalCompleteGraph n) := by
  classical
  intro m₀ H m p δ β b hb
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hd0 : 0≤δ := by positivity
  have hβ : 0≤β := by dsimp [β]; exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  have hGeom := wheel_integerCut_corridor hn hη.le hη1 H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hGeom
  have hm : 0<m := (by positivity : (0:ℝ)<(n:ℝ)^(3/2+η)/4).trans_le hGeom.1
  let stay' (i : ℕ) := 1-3*β/(m₀-3*(i:ℝ))
  let stay (i : ℕ) := if i<H then stay' i else 0
  have hS (i : ℕ) : 0≤stay i ∧ stay i≤1 := by
    by_cases hi : i<H
    · have h1 : (i:ℝ)≤H := by exact_mod_cast hi.le
      have h2 : m≤m₀-3*(i:ℝ) := by dsimp [m]; linarith
      have h3 := (div_le_div_of_nonneg_left (by positivity : 0≤3*β) hm h2).trans hb.le
      have h4 : 0≤3*β/(m₀-3*(i:ℝ)) := div_nonneg (by positivity) (hm.le.trans h2)
      simp only [stay,ite_eq_left hi,stay']
      exact ⟨by linarith,by linarith⟩
    · simp [stay,hi]
  have hStep (i : ℕ) (G : Graph) (hG : good i G)
      (hF : ∀ e∈F,e∈G) (hA : (liveProposals (physicalCompleteOffers n) G).Nonempty) :
      stay i*((liveProposals (physicalCompleteOffers n) G).card:ℝ) ≤
        ((liveProposals (physicalCompleteOffers n) G).filter (fun t=>∀ e∈F,e∈removeOffer G t)).card := by
    by_cases hi : i<H
    · obtain ⟨hLe,hAcc,hRows⟩ := hGood i G hG
      obtain ⟨_,hMass,hAlive,Y,hY,hRow⟩ := t4_arbitrary_cut_good_rows hη.le hη1 n hn a i G hLe hAcc hRows
      have hY0 := (Real.rpow_pos_of_pos hn0 _).trans_le hY
      have h := t4_step_seed_stay_lower _ F G hF hA hAlive Y δ hY0 hd0 hδ hRow
      rw [hMass] at h
      simpa only [stay,ite_eq_left hi,stay',β,mul_assoc] using h
    · simp [stay,hi]
  have h := t4_survival_lower_with_failed_gate (physicalCompleteOffers n) F good stay hS hStep
    H 0 (physicalCompleteGraph n) hF
  rw [t4PrefixFloor_congr_before H H 0 (by omega) (B:=stay') (fun j hj=>ite_eq_left hj)] at h
  have hBase := t4PrefixFloor_mass_ratio m₀ β b (β/(1-b)) H 0 (by simpa [m] using hm) hβ
    (by simp [b,m]) hb le_rfl
  simp only [Nat.zero_add,Nat.cast_zero,mul_zero,sub_zero] at hBase
  change p^(β/(1-b))≤t4PrefixFloor stay' H 0 at hBase
  linarith only [h,hBase,hPass]

#print axioms t4_portable_guarded_seed_lower
end
end JSP960.BookPrivateCavity.SameM
