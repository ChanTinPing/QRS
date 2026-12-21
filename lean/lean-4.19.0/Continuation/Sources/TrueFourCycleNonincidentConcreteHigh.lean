module

public import TrueFourCycleNonincidentActualHighPrefix
public import TrueFourCycleNonincidentActualOverflowConfig
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Set Filter
open JSP960.BookPrivateCavity
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The high branch has the same physical catalogue and same ambient tape
as the original disparity event, even when that catalogue depends on the
accepted prefix. Native costs are paid with fixed numeric seed labels. -/
theorem eventually_nonincident_concrete_high
    (δ : ℕ→ℝ) {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,∀ {I : Type*} [Fintype I] (off : I)
      (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
      (e f : Edge) (_hne : e≠f) (seen : Finset ℕ) (_hSeen : seen.card≤4)
      (z : Offer) (seed : Finset Edge) (y : ℕ),
    let steps := lowerCommonSteps n
    let cap := nativeTerminalWidth n
    let D := lowerCommonD n
    let k := nativeTerminalDepth n
    let eta := 3*(n:ℝ)^(-a/4)
    ∀ (_track : InducedSpreadTracker T good cap steps n (lowerCommonM₀ n) (δ n)
        (lowerCommonEll n)) (_hcanon : ∀ e∈g.toFinset,e.1<e.2)
      (cfg : ∀ h : PrefixTrace steps,
        Option (NativeNonincidentCase I off z (host g h) seed y n)),
      (∀ h K,cfg h=some K → K.os.toFinset.card≤n^3) →
      (∀ h K,cfg h=some K → K.e.val=e ∧ K.f.val=f ∧ terminalSeen K.e K.f=seen) →
      (∀ h K,cfg h=some K →
        BannedPrivateUpper (host g h) K.os k k D eta (2+2*(19*40))) →
      mixedClockMass (prefixLaw T steps g) (fun _=>PriorityClockLaw.clockMeasure clockMeasure)
        (fun h=>{x : ClockWithout off→ℝ | traceGood good 0 g h ∧
          ∃ K,cfg h=some K ∧ nativeTerminalClockGate k (K.localTape x) ∧
            40≤nativeTerminalFourExtra K.init K.label K.pivot k k K.e K.f (K.localTape x)})≤
        2*(n:ℝ)^(-16:ℝ) := by
  classical
  filter_upwards [eventually_nonincident_native_high_off_prefix δ hu ha hδ] with n hHigh
  intro I hI off T g good e f hne seen hSeen z seed y steps cap D k eta
    track hcanon cfg hCard hLabels hPrice
  let A (h : PrefixTrace steps) := {x : ClockWithout off→ℝ | traceGood good 0 g h ∧
      ∃ K,cfg h=some K ∧ nativeTerminalClockGate k (K.localTape x) ∧
        40≤nativeTerminalFourExtra K.init K.label K.pivot k k K.e K.f (K.localTape x)}
  have hWitness (h : PrefixTrace steps) :
      ∃ (os : List Offer) (C : Option (ActualFourOverflowHost Unit (host g h) os k k n e f seen D eta))
        (pivot : Option (OfferType os)) (emb : (OfferType os×Bool)↪I),
        os.toFinset.card≤n^3 ∧
        ∀ x∈A h, traceGood good 0 g h ∧ ∃ K u', ∃ (hOff : emb (u',false)=off),
          C=some K ∧ pivot=some u' ∧ K.t=2 ∧
          actualFourOverflow K (nativeFin2Tape (fillOffClock (u',false) 1
            (fun t=>x ⟨emb t.val,fun he=>t.property (emb.injective (he.trans hOff.symm))⟩))) := by
    cases hK : cfg h with
    | none =>
      have hEmpty (j : OfferType []×Bool) : False := List.not_mem_nil (List.mem_toFinset.mp j.1.property)
      refine ⟨[],none,none,⟨fun j=>False.elim (hEmpty j),
        fun j _ _=>False.elim (hEmpty j)⟩,by simp,?_⟩
      simp [A,hK]
    | some K =>
      obtain ⟨he,hf,hS⟩ := hLabels h K hK
      subst e
      subst f
      subst seen
      let C := K.overflowConfig k k (by omega) D eta (hPrice h K hK)
      refine ⟨K.os,some C,some (K.label K.pivot),K.embed,hCard h K hK,?_⟩
      intro x hx
      obtain ⟨hGood,J,hJ,hGate,hOver⟩ := hx
      have hEq : J=K := Option.some.inj (hJ.symm.trans hK)
      subst J
      exact ⟨hGood,C,K.label K.pivot,K.offType,rfl,rfl,rfl,
        actual_nonincident_high_is_real_native_overflow K k k (by omega) D eta
          (hPrice h K hK) (K.localTape x) hGate hOver⟩
  choose os C pivot emb hSize hCover using hWitness
  exact hHigh off T g good e f hne seen hSeen track hcanon os C pivot emb A hSize
    (fun h _=>hCover h)

end
end JSP960.TrueFourCycle
