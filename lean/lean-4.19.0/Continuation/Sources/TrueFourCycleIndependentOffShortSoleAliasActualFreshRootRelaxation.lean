module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRelaxedWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Outside the retained depth interval, all words are excluded;
inside it, exactly the words with an old-label visit are excluded. -/
def offShortFreshActualRemovedWords
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (s : OffFreshBackwardState G) (J B a b k : ℕ) :=
  (offShortTrueBackToRoot hw e k s).filter
    (fun W=>¬(B≤k ∧ k+1+a+b≤J ∧ ∀ j,¬offFreshActualBadLabelAt s W j))

theorem off_short_fresh_actual_relaxation_root_le (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,offShortReleaseGood N i G→
    ∀ (d B a b : ℕ) (base : Offer) (shared : Bool) (e : CutEdge G) (h : ℝ),
    let J := offShortReleaseCutoff L N
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    J<d → 0<h → 0≤degreeGateModelQ h 1 →
    |offShortFreshActualRestoredRoot N d L B a b G base shared h e -
      offShortFreshActualRelaxedRoot N d L a b J G base shared h e|≤
      ∑ f : CutEdge G,∑ p∈offShortFreshActualPortsAtPivot N d L a b G base shared f,
        let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
        ∑ k∈range J,((offShortFreshActualRemovedWords hw e s J B a b k).card:ℝ)*
          (h*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)) := by
  filter_upwards [off_short_actual_fresh_restored_root_readout L] with N hN
  intro i hi G hg d B a b base shared e h J T hw hd hh hq
  rw [hN i hi G hg d B a b base shared e h hd,
      off_short_fresh_actual_relaxed_root_words N d L a b J G base shared h hh e]
  simp only [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _=>?_ )
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _=>?_ )
  let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
  let A k := offShortTrueBackToRoot hw e k s
  let W k := h*((-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))
  let ok k := B≤k ∧ k+1+a+b≤J
  let keep k u := ok k ∧ ∀ j,¬offFreshActualBadLabelAt (T:=T) s u j
  have hSum :
      (∑ k∈offShortFreshKeptDepths J B a b,
        (((A k).filter (fun R=>∀ j,¬offFreshActualBadLabelAt s R j)).card:ℝ)*W k) =
      ∑ k∈range J,(((A k).filter (keep k)).card:ℝ)*W k := by
    unfold offShortFreshKeptDepths
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ok k
    · rw [ite_eq_left hk]; simp only [keep,hk,true_and]
    · rw [ite_eq_right hk]; simp [keep,hk]
  change |(∑ k∈offShortFreshKeptDepths J B a b,
        (((A k).filter (fun R=>∀ j,¬offFreshActualBadLabelAt s R j)).card:ℝ)*W k) -
      ∑ k∈range J,((A k).card:ℝ)*W k|≤_
  rw [hSum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _=>?_ )
  have hc := Finset.card_filter_add_card_filter_not (s:=A k) (p:=keep k)
  have he : ((A k).card:ℝ) = (((A k).filter (keep k)).card:ℝ) +
      ((offShortFreshActualRemovedWords hw e s J B a b k).card:ℝ) := by
    have heq : (A k).filter (fun x=>¬keep k x) = offShortFreshActualRemovedWords hw e s J B a b k := by
      ext x
      simp only [A, Finset.mem_filter, keep, ok, offShortFreshActualRemovedWords, and_assoc]
    rw [heq] at hc
    exact_mod_cast hc.symm
  rw [he,show ∀ x y w : ℝ,x*w-(x+y)*w=-(y*w) by intros; ring,abs_neg,abs_mul]
  simp [s,W,abs_mul,abs_of_nonneg hh.le,abs_pow,abs_of_nonneg hq,
    abs_of_nonneg (degree_gate_fork_mass_pos h hh a b (k+1))]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
