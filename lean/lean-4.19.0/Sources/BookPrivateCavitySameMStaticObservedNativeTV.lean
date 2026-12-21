module


public import BookPrivateCavitySameMStaticObservedActualLaws
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology
variable (V : Type*) [Fintype V] [DecidableEq V]

noncomputable def nativeSameMTV : ℝ := by
  classical
  exact finiteTV (actualPhysicalStaticLaw V) (actualSameMCandidateLaw V)

theorem nativeSameMTV_eq_common :
    nativeSameMTV V=1-weightedTest (staticCommonMass (actualPhysicalStaticMass V)) (fun _=>true) := by
  classical
  unfold nativeSameMTV
  rw [finiteTV_eq_one_sub_overlap]
  congr 1
  unfold overlapProb weightedTest
  apply Finset.sum_congr rfl
  intro G _
  simp [bit,fullWeight,actualPhysicalStaticLaw,actualSameMCandidateLaw,staticCommonMass]

theorem weightedTest_complement_law {Ω : Type*} [Fintype Ω] (P : Ω→ℝ) (hP : ∑ x,P x=1) (p : Ω→Bool) :
    weightedTest P (fun x=> !p x)=1-weightedTest P p := by
  have h : weightedTest P (fun x=> !p x)+weightedTest P p=1 := by
    unfold weightedTest
    rw [←Finset.sum_add_distrib,←hP]
    exact Finset.sum_congr rfl (fun x _=>by cases h : p x <;> simp [h])
  linarith

theorem nativeSameM_overlap_le_C4_windows :
    let P := actualPhysicalStaticMass V
    let R := fun G : StaticParityGraphType V ((Fintype.card V+1)%2) =>
      within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4) G
    weightedTest (staticCommonMass P) (fun _=>true) ≤
      weightedTest P (fun G=> !R G)+
        weightedTest (staticCommonMass P) (fun G=>c4StaticWindowBad G.1)+
        weightedTest P (fun G=>c4BiasWindowBad G.1) := by
  classical
  let P := actualPhysicalStaticMass V
  let R := fun G : StaticParityGraphType V ((Fintype.card V+1)%2) =>
    within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4) G
  have hR (G) (hc : c4StaticWindowBad G.1=false) (hb : c4BiasWindowBad G.1=false) : R G=false := by
    have h := radius_quarter_of_color_and_bias G.1 hc hb
    dsimp [R,within]
    simp only [decide_eq_false_iff_not]
    intro h'
    have h1 := (abs_lt.mp h).2
    have h2 := (abs_lt.mp h').1
    linarith
  unfold weightedTest
  dsimp only
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  let p := P G
  let c := staticCommonMass P G
  have hp : 0≤p := actualPhysicalStaticMass_nonneg V G
  have hc : 0≤c := le_min hp (uniformMatchingSection_nonneg staticGraphEdgeCount P
    (actualPhysicalStaticMass_nonneg V) _)
  have hcp : c≤p := min_le_left _ _
  change c ≤ (if !R G then p else 0)+(if c4StaticWindowBad G.1 then c else 0)+(if c4BiasWindowBad G.1 then p else 0)
  cases h1 : R G <;> cases h2 : c4StaticWindowBad G.1 <;> cases h3 : c4BiasWindowBad G.1 <;>
    simp [h1,h2,h3] <;> try linarith
  have hh := hR G h2 h3
  simp [h1] at hh

theorem nativeSameM_TV_one_from_C4_windows
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hTrue : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1))
    (hColor : Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=>c4StaticWindowBad G.1)) atTop (𝓝 0))
    (hBias : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=>c4BiasWindowBad G.1)) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  have h := ((hTrue.const_sub (1:ℝ)).add hColor).add hBias
  simp only [sub_self,add_zero] at h
  have hRes : Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i))) (fun _=>true))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards with i
      unfold weightedTest
      simp only [if_true]
      exact Finset.sum_nonneg (fun G _=>le_min (actualPhysicalStaticMass_nonneg (W i) G)
        (uniformMatchingSection_nonneg staticGraphEdgeCount _ (actualPhysicalStaticMass_nonneg (W i)) _))
    · filter_upwards with i
      have hh := nativeSameM_overlap_le_C4_windows (W i)
      dsimp only at hh
      rw [weightedTest_complement_law _ (actualPhysicalStaticMass_total (W i))] at hh
      exact hh
  simpa only [nativeSameMTV_eq_common,sub_zero] using hRes.const_sub (1:ℝ)

end JSP960.BookPrivateCavity.SameM

