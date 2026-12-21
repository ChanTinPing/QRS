module

public import TrueFourCycleLongInjectiveOrdinaryStoppedMean
public import TrueFourCycleSameMOrdinaryNegativeDrift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- A single deterministic large depth serves every physical graph
that can occur before the actual accepted stop. The error concerns
the signed full mean, before applying negative part. -/
theorem longInjective_actual_debit_common_depth
    (N : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    ∃ D,∀ G : Graph,G.Sublist (physicalCompleteGraph N) →
      (liveProposals (physicalCompleteOffers N) G).Nonempty →
      ∀ d≥D,
      |longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)-
        ordinaryLiveMean (physicalCompleteOffers N)
          (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) 0 G|≤ε := by
  classical
  let Ω := (physicalCompleteGraph N).sublists.toFinset
  let p (G : Graph) (D : ℕ) := ∀ d≥D,
      |longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)-
        ordinaryLiveMean (physicalCompleteOffers N)
          (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) 0 G|≤ε
  have hLoc (g : Ω) : ∃ D, (liveProposals (physicalCompleteOffers N) g.val).Nonempty→p g.val D := by
    by_cases hLive : (liveProposals (physicalCompleteOffers N) g.val).Nonempty
    · have hSub := List.mem_sublists.mp (List.mem_toFinset.mp g.property)
      have hNo : g.val.Nodup := (completeInitial_nodup N).sublist hSub
      let S := ∑ e∈g.val.toFinset,|offShortReleaseActualGradient N base g.val e|
      have hS : 0≤S := sum_nonneg (fun _ _=>abs_nonneg _)
      have hE : 0<ε/(1+S) := div_pos hε (by linarith)
      obtain ⟨D,hD⟩ := longInjective_ordinary_finite_mean_close N g.val base hNo
        (fun _ he=>hSub.subset he) (fun _ he=>physicalCompleteGraph_labels N (hSub.subset he))
        hLive (ε/(1+S)) hE
      refine ⟨D,fun _ d hd=>(hD d hd).trans ?_⟩
      have H := mul_le_mul_of_nonneg_left (show S≤1+S by linarith) hE.le
      exact H.trans_eq (by field_simp [show 1+S≠0 by linarith])
    · exact ⟨0,fun H=>(hLive H).elim⟩
  let D := Finset.univ.sup (fun g : Ω=>(hLoc g).choose)
  refine ⟨D,?_⟩
  intro G hSub hLive d hd
  let g : Ω := ⟨G,List.mem_toFinset.mpr (List.mem_sublists.mpr hSub)⟩
  exact (hLoc g).choose_spec hLive d ((Finset.le_sup (Finset.mem_univ g)).trans hd)

/-- A bill for one signed sub-bank can be taken outside the max,
but the signed remainder still has one common max. This is the
monotone splice for historical's actual ordinary debit. -/
theorem longInjective_actual_debit_extract_one
    (N d i : ℕ) (G : Graph) (base : Offer) (R X ε : ℝ) (hε : 0≤ε)
    (hSum : longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)=R+X)
    (hClose :
      |longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)-
        ordinaryLiveMean (physicalCompleteOffers N)
          (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) 0 G|≤ε) :
    ordinaryNativeNegativeDebit N base (ordinaryNominalCenter N) i G≤
      max 0 (-R)+|X|+ε := by
  have hI : ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) i G =
    ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) 0 G := rfl
  unfold ordinaryNativeNegativeDebit
  rw [hI]
  rw [hSum] at hClose
  apply max_le
  · have hM := le_max_left (0:ℝ) (-R)
    linarith only [hM,abs_nonneg X,hε]
  · have hM := le_max_right (0:ℝ) (-R)
    linarith only [hM,(abs_le.mp hClose).2,neg_abs_le X]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
