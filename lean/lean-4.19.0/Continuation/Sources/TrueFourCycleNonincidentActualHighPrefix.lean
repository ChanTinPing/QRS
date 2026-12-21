module

public import TrueFourCycleNonincidentActualOverflowConfig
public import TrueFourCycleNonincidentNativeRankTail
public import TrueFourCycleNonincidentNativeLocalPay
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly MeasureTheory Filter Set
open scoped BigOperators ENNReal Classical
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
noncomputable section

/-- Move the OFF-last high-case tail through the actual accepted-prefix
mixture. The high certificate is evaluated on ordinary iid clocks only
inside the dominating measure. The outer prefix law is unchanged. -/
theorem nonincident_ambient_high_prefix_upper
    {I H : Type*} [Fintype I] (off : I) (Q : OutcomeLaw H)
    (n B D : ℕ) (e f : Edge) (seen : Finset ℕ) {d eta : ℝ}
    (host : H→Graph) (os : H→List Offer)
    (cfg : ∀ h,Option (ActualFourOverflowHost Unit (host h) (os h) B D n e f seen d eta))
    (pivot : ∀ h,Option (OfferType (os h)))
    (A : H → Set (ClockWithout off→ℝ))
    (G : ∀ h,Set (OfferType (os h)×Bool→ℝ))
    (hCard : ∀ h,(os h).toFinset.card≤n^3)
    (emb : ∀ h,(OfferType (os h)×Bool)↪I)
    (hCover : ∀ h∈Q.outcomes, ∀ x∈A h, ∃ K u, ∃ (hOff : emb h (u,false)=off),
      cfg h=some K ∧ pivot h=some u ∧ K.t=2 ∧
      actualFourOverflow K (nativeFin2Tape (fillOffClock (u,false) 1
        (fun t=>x ⟨emb h t.val,fun he=>t.property ((emb h).injective (he.trans hOff.symm))⟩))))
    (hG : ∀ h∈Q.outcomes,(A h).Nonempty → ∀ K,cfg h=some K →
      {r | actualFourOverflow K (nativeFin2Tape r)}⊆G h) :
    mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) A ≤
      (2*(n:ℝ)^3)*mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) G := by
  classical
  have hLocal (h : H) (hh : h∈Q.outcomes) :
      (PriorityClockLaw.clockMeasure clockMeasure (A h)).toReal≤
        (2*(n:ℝ)^3)*(PriorityClockLaw.clockMeasure clockMeasure (G h)).toReal := by
    by_cases hSome : (A h).Nonempty
    · obtain ⟨x,hx⟩ := hSome
      obtain ⟨K,u,hOff,hK,hu,ht,_⟩ := hCover h hh x hx
      have hS : A h⊆{x | actualFourOverflow K (nativeFin2Tape (fillOffClock (u,false) 1
        (fun t=>x ⟨emb h t.val,fun he=>t.property ((emb h).injective (he.trans hOff.symm))⟩)))} := by
        intro y hy
        obtain ⟨K',u',hOff',hK',hu',_,hyK⟩ := hCover h hh y hy
        have hKK : K'=K := Option.some.inj (hK'.symm.trans hK)
        have hUU : u'=u := Option.some.inj (hu'.symm.trans hu)
        subst K'
        subst u'
        exact hyK
      have hP := proof_indexed_off_projection_upper (emb h) off (u,false) hOff
        {r | actualFourOverflow K (nativeFin2Tape (fillOffClock (u,false) 1 r))}
      have hM : PriorityClockLaw.clockMeasure clockMeasure (A h) ≤
          (Fintype.card (OfferType (os h)×Bool):ℝ≥0∞)*
          PriorityClockLaw.clockMeasure clockMeasure {r | actualFourOverflow K (nativeFin2Tape r)} := by
        refine (measure_mono hS).trans (hP.trans ?_)
        convert native_off_overflow_rank_cost K ht u using 1
        congr 2
        exact Subsingleton.elim _ _
      have hFin : (Fintype.card (OfferType (os h)×Bool):ℝ≥0∞)*
        (PriorityClockLaw.clockMeasure clockMeasure {r | actualFourOverflow K (nativeFin2Tape r)})≠⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
      have hR := ENNReal.toReal_mono hFin hM
      rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hR
      have hC : (Fintype.card (OfferType (os h)×Bool):ℝ)≤2*(n:ℝ)^3 := by
        rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul]
        have hc := hCard h
        exact_mod_cast (show (os h).toFinset.card*2≤2*n^3 by omega)
      exact hR.trans (mul_le_mul hC
        (ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _) (measure_mono (hG h hh ⟨x,hx⟩ K hK)))
        ENNReal.toReal_nonneg (by positivity))
    · rw [Set.not_nonempty_iff_eq_empty.mp hSome,measure_empty,ENNReal.toReal_zero]
      positivity
  unfold mixedClockMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h hh
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hLocal h hh) (Q.weight_nonneg h hh)

/-- Literal high-event probability at the shared integer cutoff,
after one rank factor of size at most 2 n^3. -/
theorem eventually_nonincident_native_high_off_prefix
    (δ : ℕ→ℝ) {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,∀ {I : Type*} [Fintype I] (off : I)
      (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
      (e f : Edge) (_hne : e≠f) (seen : Finset ℕ) (_hSeen : seen.card≤4),
    let steps := lowerCommonSteps n
    let cap := nativeTerminalWidth n
    let m₀ := lowerCommonM₀ n
    let D := lowerCommonD n
    let k := nativeTerminalDepth n
    let eta := 3*(n:ℝ)^(-a/4)
    ∀ (_hTracker : InducedSpreadTracker T good cap steps n m₀ (δ n) (lowerCommonEll n))
      (_hCanon : ∀ e∈g.toFinset,e.1<e.2)
      (os : PrefixTrace steps→List Offer)
      (cfg : ∀ h,Option (ActualFourOverflowHost Unit (host g h) (os h) k k n e f seen D eta))
      (pivot : ∀ h,Option (OfferType (os h)))
      (emb : ∀ h,(OfferType (os h)×Bool)↪I)
      (A : PrefixTrace steps → Set (ClockWithout off→ℝ)),
      (∀ h,(os h).toFinset.card≤n^3) →
      (∀ h∈(prefixLaw T steps g).outcomes,∀ x∈A h,
        traceGood good 0 g h ∧ ∃ K u', ∃ (hOff : emb h (u',false)=off),
        cfg h=some K ∧ pivot h=some u' ∧ K.t=2 ∧
        actualFourOverflow K (nativeFin2Tape (fillOffClock (u',false) 1
          (fun t=>x ⟨emb h t.val,fun he=>t.property ((emb h).injective (he.trans hOff.symm))⟩)))) →
      mixedClockMass (prefixLaw T steps g) (fun _=>PriorityClockLaw.clockMeasure clockMeasure) A≤
        2*(n:ℝ)^(-16:ℝ) := by
  filter_upwards [eventually_native_terminal_high_fixed_physical δ hu ha hδ,
    eventually_ge_atTop (1:ℕ)] with n hh hn
  intro I hI off T g good e f hne seen hSeen steps cap m₀ D k eta
    hTracker hCanon os cfg pivot emb A hCard hCover
  let G (h : PrefixTrace steps) : Set (OfferType (os h)×Bool→ℝ) :=
    if traceGood good 0 g h then
      {r | ∃ K,cfg h=some K ∧ actualFourOverflow K (nativeFin2Tape r)}
    else ∅
  -- The high bound and this transfer use the same accepted prefix.
  -- Keep the history guard on the event, not on the normalized law.
  let Q := prefixLaw T steps g
  have hUpper := hh T g good e f hne seen hSeen hTracker hCanon os cfg G
    (fun h r hr=>by
      by_cases hg : traceGood good 0 g h
      · exact ⟨hg,by simpa [G,hg] using hr⟩
      · simp [G,hg] at hr)
  have hMixture := nonincident_ambient_high_prefix_upper off Q n k k e f seen
    (host g) os cfg pivot A G hCard emb (fun h hh x hx=>(hCover h hh x hx).2)
    (fun h hh hA K hK r hr=>by
      obtain ⟨x,hx⟩ := hA
      have hGood := (hCover h hh x hx).1
      simp [G,hGood]
      exact ⟨K,hK,hr⟩)
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ _ := hMixture
    _ ≤ (2*(n:ℝ)^3)*(n:ℝ)^(-19:ℝ) := mul_le_mul_of_nonneg_left hUpper (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast (n:ℝ) 3,mul_assoc,←Real.rpow_add hN]
      norm_num

#print axioms eventually_nonincident_native_high_off_prefix
end
end JSP960.TrueFourCycle
