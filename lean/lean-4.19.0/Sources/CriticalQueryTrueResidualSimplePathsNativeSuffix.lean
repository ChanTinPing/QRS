module

public import CriticalQueryTrueResidualSimplePathsNativeCount
public import TerminalDegreeActualCutBridge
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival
open BookSingleSurvival Catalog PrefixMixture RankPermutation GlobalRankLaw
open CodegreeMomentAssembly HistoryExpectation FirstMoment
open BookPrivateCavity BookPrivateCavity.SameM
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeTerminalP3Bad (N : ℕ) (lo hi : ℝ) (G : Graph) : Bool :=
  t4ClassicalBit (∃ x z : Fin N,x≠z ∧
    (residualSimpleThreePaths (degreePhysicalGraph N G) x z≤lo ∨
    hi≤residualSimpleThreePaths (degreePhysicalGraph N G) x z))

theorem p3_suffix_actual_union (N : ℕ) (G : Graph) (q δ lo hi : ℝ) (B R : ℕ)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N G) u (neighbors (degreePhysicalGraph N G) v)).card≤B)
    (hDen : ∀ x z : Fin N,x≠z → (p3PhysicalSeedPool N G x z).Nonempty)
    (hLo : ∀ x z : Fin N,x≠z →
      lo≤(1-3*δ)*q^3*((p3PhysicalSeedPool N G x z).card:ℝ))
    (hHi : ∀ x z : Fin N,x≠z →
      (1+3*δ)*q^3*((p3PhysicalSeedPool N G x z).card:ℝ)+2*(B:ℝ)^2≤hi)
    (h : ∀ x z : Fin N,∀ hxz : x≠z,
      let E := OfferType (suffixCatalog (physicalCompleteOffers N) G)
      let f := terminalSeedDegreeFraction (uniformRootLaw (p3PhysicalSeedPool N G x z) (hDen x z hxz))
        (p3RankTruth (g:=G) (os:=suffixCatalog (physicalCompleteOffers N) G) x z)
      probability (uniformFinite (GridRank E)) (fun e=>f e≤(1-3*δ)*q^3 ∨
        (1+3*δ)*q^3≤f e)≤4*Real.exp (-(R:ℝ)*q^3*δ^2/16)) :
    prob (suffixLaw (physicalCompleteOffers N) G)
      (fun e=>nativeTerminalP3Bad N lo hi (suffixTerminal (physicalCompleteOffers N) G e))≤
      (N:ℝ)^2*4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := by
  classical
  let T := physicalCompleteOffers N
  let E := OfferType (suffixCatalog T G)
  let law := uniformFinite (GridRank E)
  let ev : GridRank E→Prop := fun e=>nativeTerminalP3Bad N lo hi (suffixTerminal T G e)=true
  let excess (u : Fin N×Fin N) (e : GridRank E) : Prop := ∃ hne : u.1≠u.2,
    let f := terminalSeedDegreeFraction
      (uniformRootLaw (p3PhysicalSeedPool N G u.1 u.2) (hDen u.1 u.2 hne))
      (p3RankTruth (g:=G) (os:=suffixCatalog T G) u.1 u.2)
    f e≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f e
  have hRewrite :
      prob (suffixLaw T G) (fun e=>nativeTerminalP3Bad N lo hi (suffixTerminal T G e))=
      probability law ev := by
    rw [suffixLaw,←degree_outcome_probability_same ev]
    congr 1
    funext e
    unfold ev t4ClassicalBit
    cases nativeTerminalP3Bad N lo hi (suffixTerminal T G e) <;> simp
  rw [hRewrite]
  have hs (u : Fin N×Fin N) : probability law (excess u)≤4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := by
    by_cases he : u.1=u.2
    · simp [excess,he,probability,Real.exp_nonneg]
    · simpa only [excess,exists_prop_of_true he] using h u.1 u.2 he
  have hMono := degree_probability_mono_on_support law ev (fun e=>∃ u,excess u e) (by
    intro e _ he
    obtain ⟨x,z,hxz,hbad⟩ := (t4ClassicalBit_iff _).mp he
    refine ⟨(x,z),hxz,?_⟩
    let H := suffixTerminal T G e
    let W := List.ofFn (fun i=>(e i).1)
    have hk : degreePhysicalGraph N H≤degreePhysicalGraph N G := by
      intro u v hv
      exact ⟨hv.1,List.mem_toFinset.mpr
        (mem_of_mem_scan W G (List.mem_toFinset.mp hv.2))⟩
    have hf := p3_rank_fraction_actual_path_count hk x z hxz (hDen x z hxz) B hB
    let S := p3PhysicalSeedPool N G x z
    let f := terminalSeedDegreeFraction (uniformRootLaw S (hDen x z hxz))
      (p3RankTruth (g:=G) (os:=suffixCatalog T G) x z)
    change f e*(S.card:ℝ)≤residualSimpleThreePaths (degreePhysicalGraph N H) x z ∧
      residualSimpleThreePaths (degreePhysicalGraph N H) x z≤f e*(S.card:ℝ)+2*(B:ℝ)^2 at hf
    change f e≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f e
    have hSc : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hDen x z hxz))
    rcases hbad with hlo|hhi
    · have hb := hf.1.trans (hlo.trans (hLo x z hxz))
      exact Or.inl (le_of_mul_le_mul_right hb hSc)
    · have hb := (hHi x z hxz).trans (hhi.trans hf.2)
      exact Or.inr (le_of_mul_le_mul_right (le_of_add_le_add_right hb) hSc))
  apply hMono.trans
  calc
    _ ≤ ∑ u,probability law (excess u) := degree_probability_exist_le law excess
    _ ≤ ∑ _u : Fin N×Fin N,4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := sum_le_sum (fun u _=>hs u)
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

#print axioms p3_suffix_actual_union
end
end JSP960.TerminalDegreeAdaptive.ManySpines

