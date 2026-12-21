module

public import BookJointSurvivalFiveBranches
@[expose] public section

/-! Actual finite two-book upper, on one physically selected prefix.
Every annealed term uses the true prefix law, and the positive code
event is integrated against the original independent priority marks. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem measure_five_cover {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A Z N C I R : Set X)
    (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ Z ∨ x ∈ N ∨ x ∈ C ∨ x ∈ I ∨ x ∈ R) :
    (μ A).toReal ≤ (μ Z).toReal+(μ N).toReal+(μ C).toReal+(μ I).toReal+(μ R).toReal := by
  have hS : A ≤ᵐ[μ] ((Z ∪ (N ∪ (C ∪ (I ∪ R)))) : Set X) := by
    change ∀ᵐ x ∂μ, x ∈ A → x ∈ Z ∪ (N ∪ (C ∪ (I ∪ R)))
    simpa only [Set.mem_union] using h
  have hU : μ A ≤ μ Z+(μ N+(μ C+(μ I+μ R))) := (measure_mono_ae hS).trans
    ((measure_union_le Z _).trans (add_le_add_right
      ((measure_union_le N _).trans (add_le_add_right
        ((measure_union_le C _).trans (add_le_add_right (measure_union_le I R) _)) _)) _))
  have hF : μ Z+(μ N+(μ C+(μ I+μ R))) ≠ ⊤ := by simp [measure_ne_top]
  have ht := ENNReal.toReal_mono hF hU
  rw [ENNReal.toReal_add (measure_ne_top μ Z) (by simp [measure_ne_top]),
    ENNReal.toReal_add (measure_ne_top μ N) (by simp [measure_ne_top]),
    ENNReal.toReal_add (measure_ne_top μ C) (by simp [measure_ne_top]),
    ENNReal.toReal_add (measure_ne_top μ I) (measure_ne_top μ R)] at ht
  simpa only [add_assoc] using ht

theorem mixed_five_cover {H : Type*} (Q : OutcomeLaw H) (os : H → List Offer)
    (A Z N C I R : (h : H) → Set (OfferType (os h) → ℝ))
    (h : ∀ h ∈ Q.outcomes, ∀ᵐ x ∂offerClock (os h), x ∈ A h →
      x ∈ Z h ∨ x ∈ N h ∨ x ∈ C h ∨ x ∈ I h ∨ x ∈ R h) :
    mixedClockMass Q (fun h => offerClock (os h)) A ≤
      mixedClockMass Q (fun h => offerClock (os h)) Z + mixedClockMass Q (fun h => offerClock (os h)) N +
      mixedClockMass Q (fun h => offerClock (os h)) C + mixedClockMass Q (fun h => offerClock (os h)) I +
      mixedClockMass Q (fun h => offerClock (os h)) R := by
  unfold mixedClockMass
  simp only [← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (Q.weight_nonneg u hu)
  let : IsFiniteMeasure (offerClock (os u)) := by
    unfold offerClock PriorityClockLaw.clockMeasure
    infer_instance
  exact measure_five_cover (offerClock (os u)) (A u) (Z u) (N u) (C u) (I u) (R u) (h u hu)

def bookSupportCap (r a D : ℕ) : ℕ := r+(r+1)+2*(2*((2*a+15)*(r+1))*D+1)

theorem normalSize_le_cap {n r a D : ℕ} (z : NormalID n r a D) :
    normalSize z ≤ bookSupportCap r a D := by
  have hj : z.1.val+1 ≤ r := z.1.isLt
  have hb : z.2.1.val ≤ (4*a+24)*(z.1.val+1)*D := by have := z.2.1.isLt; omega
  have hs : (4*a+24)*(z.1.val+1)*D ≤ 2*((2*a+15)*(r+1))*D := by
    apply Nat.mul_le_mul_right
    rw [show 2*((2*a+15)*(r+1)) = (2*(2*a+15))*(r+1) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold normalSize bookSupportCap
  omega

theorem cappedSize_le_cap {n r a D : ℕ} (z : CappedID n r a D (r+1)) :
    cappedSize z ≤ bookSupportCap r a D := by
  have hb : z.2.1.val < 2*((2*a+15)*(r+1))*D+1 := z.2.1.isLt
  unfold cappedSize bookSupportCap
  omega

set_option maxHeartbeats 800000 in
theorem finite_two_book_physical_upper {H : Type*} (Q : OutcomeLaw H)
    (host : H → Graph) (os : H → List Offer) (good : H → Bool)
    (F : Finset Edge) (hFpos : 0 < F.card) (n a D L B N : ℕ) {d eta C p : ℝ}
    (hD : 0 < D) (hB : 0 < B) (hDepth : D ≤ L+1)
    (hd : 0 < d) (he : 0 ≤ eta) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hinit : ∀ h T, T ∈ os h → Eligible (host h) T)
    (hKeep : ∀ h T, T ∈ os h → enabled F T = true)
    (hNodup : ∀ h ∈ Q.outcomes, (host h).Nodup ∧ (os h).Nodup)
    (hCanon : ∀ h ∈ Q.outcomes, good h = true → ∀ e ∈ (host h).toFinset, e.1 < e.2)
    (hLabel : ∀ h ∈ Q.outcomes, good h = true → ∀ e ∈ (host h).toFinset, e.2 < n)
    (hSparse : ∀ U, (within U F).card ≤ a*U.card)
    (hSpread : ∀ E : Finset Edge, E.card ≤ bookSupportCap F.card a D →
      prob Q (bareSeed host good E) ≤ C*p^E.card)
    (hRoster : ∀ h ∈ Q.outcomes, bareSeed host good F h = true →
      (os h).toFinset.card ≤ N ∧ ∀ e : Edge, (incidence (os h).toFinset e).card ≤ B)
    (hPrivate₀ : ∀ h ∈ Q.outcomes, good h = true → ∀ hF : F ⊆ (host h).toFinset,
      SeedPrivateUpper hF (os h) L D d eta)
    (hPrivateN : ∀ h ∈ Q.outcomes, good h = true →
      BannedPrivateUpper (host h) (os h) L D d eta (2+(4*a+24)*F.card))
    (hPrivateC : ∀ h ∈ Q.outcomes, good h = true →
      BannedPrivateUpper (host h) (os h) L D d eta (2+2*((2*a+15)*(F.card+1)))) :
    mixedClockMass Q (fun h => offerClock (os h)) (suffixQuery host os good F) ≤
      C*p^F.card*((1+eta)*benchmark d 1)^F.card +
      (∑ z : NormalID n F.card a D, (C*p^normalSize z)*normalPrice d eta z) +
      (∑ z : CappedID n F.card a D (F.card+1), (C*p^cappedSize z)*cappedPrice d eta z) +
      C*p^(F.card+(F.card+1))*(2*(F.card:ℝ))^(2*(F.card+1)) +
      C*p^F.card*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ)) := by
  classical
  let A := suffixQuery host os good F
  let Z := zeroBranch host os good F hinit D L
  let AN := normalBranch host os good F hinit D L
  let AC := capBranch host os good F hinit D L
  let I := initialBranch host os good F
  let R := rawBranch host os good F D
  have hBase := hSpread F (by unfold bookSupportCap; omega)
  have hZ : mixedClockMass Q (fun h => offerClock (os h)) Z ≤
      C*p^F.card*((1+eta)*benchmark d 1)^F.card := by
    have hz0 : 0 ≤ ((1+eta)*benchmark d 1)^F.card := by
      have h := (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
      positivity
    refine (mixed_clock_gate_upper Q os (bareSeed host good F) Z _ hz0 ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hBase hz0)
    · intro h _ x hx
      obtain ⟨hg,hF,_⟩ := hx
      simp [bareSeed,hg,hF]
    · intro h hh hg
      have hBare : good h = true ∧ F ⊆ (host h).toFinset := by simpa [bareSeed] using hg
      have hE : Z h = seedClockZero (B := L) (hinit h) hBare.2 D := by
        ext x
        constructor
        · rintro ⟨_,hF,hP⟩
          exact hP
        · exact fun hx => ⟨hBare.1,hBare.2,hx⟩
      rw [hE]
      exact actual_seed_zero_upper (hinit h) hBare.2 D hDepth
        (hCanon h hh hBare.1) (hKeep h) (hPrivate₀ h hh hBare.1 hBare.2)
  have hN : mixedClockMass Q (fun h => offerClock (os h)) AN ≤
      ∑ z : NormalID n F.card a D, (C*p^normalSize z)*normalPrice d eta z := by
    apply mixed_physical_decoder_bound Q host os good (normalRead F) normalSize
      (normalPrice d eta) F D L AN hC hp (normalPrice_nonneg hd he)
    · rintro E ⟨c,G,M,hRead,hSz⟩
      exact hSpread E (hSz.symm ▸ normalSize_le_cap c)
    · intro h hh x hx
      obtain ⟨hg,hi,hNo,hF,hPass,hPos,hUp⟩ := hx
      exact ⟨hg,normalActual_cover F hF (hinit h) (hKeep h) (hCanon h hh hg)
        (hLabel h hh hg) a hSparse D hDepth x hi hNo hd he hPass hPos hUp (hPrivateN h hh hg)⟩
  have hCap : mixedClockMass Q (fun h => offerClock (os h)) AC ≤
      ∑ z : CappedID n F.card a D (F.card+1), (C*p^cappedSize z)*cappedPrice d eta z := by
    apply mixed_physical_decoder_bound Q host os good (cappedRead F) cappedSize
      (cappedPrice d eta) ∅ D L AC hC hp (cappedPrice_nonneg hd he)
    · rintro E ⟨c,G,M,hRead,hSz⟩
      exact hSpread E (hSz.symm ▸ cappedSize_le_cap c)
    · intro h hh x hx
      obtain ⟨hg,hi,hNo,hF,hStart,hEnd⟩ := hx
      have hi' : (seedExtra (B := L) (hinit h) hF []).card < F.card+1 := by
        rwa [seed_extra_initial]
      exact ⟨hg,cappedActual_cover F hF (hinit h) (hKeep h) (hCanon h hh hg)
        (hLabel h hh hg) a hSparse D hDepth x hi hNo hd he hFpos (F.card+1)
        (by omega) hi' hEnd (hPrivateC h hh hg)⟩
  have hI := mixed_initial_extra_bound Q host os good F (F.card+1) I hC hp
    (fun h _ x hx => hx) (fun E hE => hSpread E (by rw [hE]; unfold bookSupportCap; omega))
  have hRaw := mixed_raw_depth_bound Q host os good F D B N hD hB R hC hp
    hRoster (fun h _ x hx => hx.1) (fun h _ x hx => hx.2) hBase
  exact (mixed_five_cover Q os A Z AN AC I R (fun h hh =>
    five_branch_cover host os good F hinit D L h (hNodup h hh).1 (hNodup h hh).2)).trans
      (add_le_add (add_le_add (add_le_add (add_le_add hZ hN) hCap) hI) hRaw)

end JSP960.BookJointSurvival.Timeline

