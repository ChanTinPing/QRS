module

public import BookJointSurvivalBranchCodes
public import BookJointSurvivalPhysicalZero
@[expose] public section

/-! Initial overshoot is paid only at the prefix. A raw-depth tail
also keeps the whole bare-prefix factor. These bounds never discard
a rare positive prefix event by an absolute error. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def bareSeed {H : Type*} (host : H → Graph) (good : H → Bool)
    (F : Finset Edge) (h : H) : Bool := by
  classical
  exact good h && decide (F ⊆ (host h).toFinset)

noncomputable def initialExtra (g : Graph) (F : Finset Edge) : Finset Edge :=
  within (extraSupport F) g.toFinset \ F

noncomputable def initialExtraUniverse (F : Finset Edge) : Finset Edge :=
  (extraSupport F ×ˢ extraSupport F) \ F

theorem initialExtra_subset_universe (g : Graph) (F : Finset Edge) :
    initialExtra g F ⊆ initialExtraUniverse F := by
  intro e he
  obtain ⟨hV,hF⟩ := Finset.mem_sdiff.mp he
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp hV
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hF⟩

theorem mixed_clock_gate_upper {H : Type*} (Q : OutcomeLaw H)
    (os : H → List Offer) (gate : H → Bool) (A : ∀ h, Set (OfferType (os h) → ℝ))
    (U : ℝ) (_hU : 0 ≤ U)
    (hGate : ∀ h ∈ Q.outcomes, ∀ x ∈ A h, gate h = true)
    (hPrice : ∀ h ∈ Q.outcomes, gate h = true → (offerClock (os h) (A h)).toReal ≤ U) :
    mixedClockMass Q (fun h => offerClock (os h)) A ≤ prob Q gate * U := by
  classical
  unfold mixedClockMass prob
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  cases hc : gate h
  · have hE : A h = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have hp := hGate h hh x hx
      simp [hc] at hp)
    simp [hE,bit]
  · simpa only [bit,hc,ite_true,one_mul] using hPrice h hh hc

theorem mixed_initial_extra_bound {H : Type*} (Q : OutcomeLaw H)
    (host : H → Graph) (os : H → List Offer) (good : H → Bool) (F : Finset Edge) (q : ℕ)
    (A : ∀ h, Set (OfferType (os h) → ℝ)) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hGate : ∀ h ∈ Q.outcomes, ∀ x ∈ A h,
      bareSeed host good F h = true ∧ q ≤ (initialExtra (host h) F).card)
    (hSpread : ∀ E : Finset Edge, E.card = F.card+q →
      prob Q (bareSeed host good E) ≤ C*p^E.card) :
    mixedClockMass Q (fun h => offerClock (os h)) A ≤ C*p^(F.card+q) * (2*(F.card:ℝ))^(2*q) := by
  classical
  let U := initialExtraUniverse F
  let s := U.powersetCard q
  let gate : H → Bool := fun h => bareSeed host good F h && decide (q ≤ (initialExtra (host h) F).card)
  have hM := mixed_clock_gate_upper Q os gate A 1 zero_le_one
    (fun h hh x hx => by simpa [gate] using hGate h hh x hx)
    (fun h _ _ => by
      let : IsProbabilityMeasure (offerClock (os h)) := by
        unfold offerClock PriorityClockLaw.clockMeasure
        infer_instance
      apply (show (offerClock (os h) (A h)).toReal ≤ (1 : ℝ≥0∞).toReal from
        ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)).trans_eq
      exact ENNReal.toReal_one)
  rw [mul_one] at hM
  have hCov := prob_cover Q s gate (fun X => bareSeed host good (F∪X)) ?_
  · have hSumm : (∑ X ∈ s, prob Q (bareSeed host good (F∪X))) ≤ s.card * (C*p^(F.card+q)) := by
      have hTerm : ∀ X ∈ s, prob Q (bareSeed host good (F∪X)) ≤ C*p^(F.card+q) := by
        intro X hX
        obtain ⟨hSub,hQ⟩ := Finset.mem_powersetCard.mp hX
        have hD : Disjoint F X := Finset.disjoint_left.mpr (fun e he hx =>
          (Finset.mem_sdiff.mp (hSub hx)).2 he)
        have he : (F∪X).card = F.card+q := by rw [Finset.card_union_of_disjoint hD,hQ]
        simpa only [he] using hSpread (F∪X) he
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum hTerm : (∑ X ∈ s, prob Q (bareSeed host good (F∪X))) ≤
          ∑ _X ∈ s,C*p^(F.card+q))
    have hs : s.card ≤ (2*F.card)^(2*q) := by
      have hU : U.card ≤ (2*F.card)^2 := by
        unfold U initialExtraUniverse
        refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
        rw [Finset.card_product,pow_two]
        exact Nat.mul_le_mul (extraSupport_card_le F) (extraSupport_card_le F)
      dsimp [s]
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow U.card q).trans (by
        rw [pow_mul]
        exact Nat.pow_le_pow_left hU q)
    calc
      _ ≤ _ := hM.trans (hCov.trans hSumm)
      _ ≤ ((2*(F.card:ℝ))^(2*q))*(C*p^(F.card+q)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hs
      _ = _ := mul_comm ..
  · intro h _ hh
    have hg : good h = true ∧ F ⊆ (host h).toFinset ∧
        q ≤ (initialExtra (host h) F).card := by simpa [gate,bareSeed,and_assoc] using hh
    obtain ⟨X,hX,hQ⟩ := Finset.exists_subset_card_eq hg.2.2
    refine ⟨X,Finset.mem_powersetCard.mpr ⟨hX.trans (initialExtra_subset_universe (host h) F),hQ⟩,?_⟩
    simp only [bareSeed,hg.1,Bool.true_and,decide_eq_true_eq,Finset.union_subset_iff]
    exact ⟨hg.2.1,fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hX he)).1).1⟩

theorem mixed_raw_depth_bound {H : Type*} (Q : OutcomeLaw H)
    (host : H → Graph) (os : H → List Offer) (good : H → Bool) (F : Finset Edge)
    (D B N : ℕ) (hD : 0 < D) (hB : 0 < B)
    (A : ∀ h, Set (OfferType (os h) → ℝ)) {C p : ℝ} (_hC : 0 ≤ C) (_hp : 0 ≤ p)
    (hRoster : ∀ h ∈ Q.outcomes, bareSeed host good F h = true →
      (os h).toFinset.card ≤ N ∧ ∀ e : Edge, (incidence (os h).toFinset e).card ≤ B)
    (hGate : ∀ h ∈ Q.outcomes, ∀ x ∈ A h, bareSeed host good F h = true)
    (hA : ∀ h ∈ Q.outcomes, ∀ x ∈ A h,
      rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D)
    (hSpread : prob Q (bareSeed host good F) ≤ C*p^F.card) :
    mixedClockMass Q (fun h => offerClock (os h)) A ≤
      C*p^F.card*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ)) := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let U : ℝ := (N:ℝ)*(3*(B:ℝ))^D/(D.factorial : ℝ)
  have hU : 0 ≤ U := by unfold U; positivity
  refine (mixed_clock_gate_upper Q os _ A U hU hGate ?_).trans
    (mul_le_mul_of_nonneg_right hSpread hU)
  intro h hh hg
  obtain ⟨hN,hInc⟩ := hRoster h hh hg
  have hSub : A h ⊆ {x : OfferType (os h) → ℝ |
    rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D} := by
    intro x hx
    exact hA h hh x hx
  have hMass := (measure_mono (μ := offerClock (os h)) hSub).trans
    (global_offer_walk_mass (os h) B hB hInc D hD clockMeasure)
  have hFin : (((((os h).toFinset.card)*(3*B)^D : ℕ) : ℝ≥0∞) *
      (D.factorial : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [Nat.factorial_ne_zero])
  have hm := ENNReal.toReal_mono hFin hMass
  refine hm.trans ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  unfold U
  rw [div_eq_mul_inv]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)) (by positivity)

end JSP960.BookJointSurvival.Timeline

