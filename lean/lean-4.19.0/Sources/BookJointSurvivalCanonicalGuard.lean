import BookJointSurvivalCompleteRoster

/-! Physical accepted-state invariants from the complete graph; all
size and labeling fields in the base graph interface are automatic. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival PrefixMixture JointRankLaw IntegerCut RankPermutation
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

def CompleteAcceptedAt (n i : ℕ) (G : Graph) : Prop :=
  physicalCompleteStateOK n ⟨G,i,fun _ => 0,fun _ => 0⟩

theorem CompleteAcceptedAt.start {n : ℕ} : CompleteAcceptedAt n 0 (completeInitialList n) :=
  physicalCompleteStateOK_start n

theorem CompleteAcceptedAt.step {n i : ℕ} {G : Graph} {t : Offer}
    (h : CompleteAcceptedAt n i G) (hT : Eligible G t) :
    CompleteAcceptedAt n (i+1) (removeOffer G t) :=
  physicalCompleteStateOK_next h hT

theorem complete_accepted_geometry {n i : ℕ} {G : Graph} (h : CompleteAcceptedAt n i G) :
    G.Nodup ∧ (G.toFinset.card:ℝ)=lowerCommonM₀ n-3*(i:ℝ) ∧
      ∀ e ∈ G, e.1 < e.2 ∧ e.2 < n := by
  have hh : (G.toFinset.card:ℝ)+3*(i:ℝ)=lowerCommonM₀ n := by
    change (G.toFinset.card:ℝ)+3*(i:ℝ) = (n.choose 2:ℝ)
    exact_mod_cast h.2.1
  exact ⟨h.1,by linarith,h.2.2⟩

def canonicalTrackCriterion (n : ℕ) (u δ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  i ≤ lowerCommonSteps n ∧
  (∀ e ∈ G,
    (1-δ)*(n*((lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n)^2) ≤
      ((trackingWedges (completeTriangleRoster n) G e).card:ℝ) ∧
    ((trackingWedges (completeTriangleRoster n) G e).card:ℝ) ≤
      (1+δ)*(n*((lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n)^2)) ∧
  (i = lowerCommonSteps n → ∀ x : GraphVertex G, ∀ b : ℕ, b+3 ≤ sharedWheelOrder →
    ((motifLive (Finset.univ : Finset (WheelEmbedding n b x.1)) wheelRequired G).card:ℝ) ≤
      (1+(n:ℝ)^(-u))*(lowerCommonD n)^(b+3))

def canonicalBaseGuard (n : ℕ) (u δ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  CompleteAcceptedAt n i G ∧ canonicalTrackCriterion n u δ i G

theorem canonical_complete_base_data {n : ℕ} (hn : 12 ≤ n) (u δ : ℝ) :
    SharedCutBaseData n u δ (completeTriangleRoster n) (completeInitialList n) (canonicalBaseGuard n u δ) := by
  have hp : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) := by
    obtain ⟨h,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le (by norm_num [sharedCutEta]) hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _).trans_le h
  refine ⟨completeInitial_nodup n,completeTriangleRoster_card n,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ he
    exact (completeInitial_mem n x y).mp (List.mem_toFinset.mp he)
  · rintro i G ⟨hReach,hi,hCount,_⟩
    obtain ⟨hd,hM,hLab⟩ := complete_accepted_geometry hReach
    refine ⟨hi,hd,hM,?_,hLab,hCount⟩
    have h := (show (i:ℝ) ≤ (lowerCommonSteps n:ℝ) by exact_mod_cast hi)
    have hm : 0 < (G.toFinset.card:ℝ) := by rw [hM]; linarith
    by_contra! h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0,Finset.card_empty,Nat.cast_zero] at hm
    linarith
  · intro G hG
    apply completeTriangleRoster_covers
    intro e he
    exact ((complete_accepted_geometry hG.1).2.2 e (List.mem_toFinset.mp he)).2
  · exact fun G hG => hG.2.2.2 rfl

theorem complete_traceGood_iff_raw_criterion {n i : ℕ} {G : Graph}
    (hReach : CompleteAcceptedAt n i G) (crit : ℕ → Graph → Prop)
    (h : ℕ) (order : List Offer) :
    traceGood (fun j H => CompleteAcceptedAt n j H ∧ crit j H) i G
        (acceptedTrace h (scan G order).2) ↔
      traceGood crit i G (acceptedTrace h (scan G order).2) := by
  induction order generalizing h i G with
  | nil =>
    cases h with
    | zero => simp [traceGood,hReach]
    | succ h => simp [scan,acceptedTrace,traceGood]
  | cons a tail ih =>
    by_cases hE : Eligible G a
    · cases h with
      | zero => simp [traceGood,hReach]
      | succ h =>
        simp only [scan,if_pos hE,acceptedTrace,traceGood,Option.isSome_some,true_and,
          PrefixMixture.advance]
        rw [ih (CompleteAcceptedAt.step hReach hE)]
        tauto
    · simp only [scan,if_neg hE]
      exact ih hReach h

theorem complete_actual_gate_iff_criterion (n : ℕ) (u δ : ℝ) (r : ActualRank (completeTriangleRoster n)) :
    actualRankGate (completeTriangleRoster n) (lowerCommonSteps n) (completeInitialList n)
      (canonicalBaseGuard n u δ) r =
    actualRankGate (completeTriangleRoster n) (lowerCommonSteps n) (completeInitialList n)
      (canonicalTrackCriterion n u δ) r := by
  apply Bool.eq_iff_iff.mpr
  simp only [actualRankGate,decide_eq_true_eq,canonicalBaseGuard]
  exact complete_traceGood_iff_raw_criterion (CompleteAcceptedAt.start (n:=n)) _ _ _

end
end JSP960.BookJointSurvival.Timeline
