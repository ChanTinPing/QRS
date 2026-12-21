module

public import TrueFourCycleOffLastRareTransfer
public import TrueFourCycleOffFixedPaidMass
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped ENNReal Classical
noncomputable section

def clockWithoutSumEquiv {I : Type*} (off : I) : (ClockWithout off⊕Unit) ≃ I := by
  classical
  exact
    { toFun := Sum.elim Subtype.val (fun _=>off)
      invFun := fun i=>if h : i=off then Sum.inr () else Sum.inl ⟨i,h⟩
      left_inv := by
        intro q
        cases q with
        | inl j => simp [j.property]
        | inr u => cases u; simp
      right_inv := by intro j; by_cases h : j=off <;> simp [h] }

theorem off_one_fill_coordinate_eq {I : Type*} (off : I) (x : ClockWithout off→ℝ) :
    (fillOffClock off 1 x) ∘ clockWithoutSumEquiv off=offClockOne x := by
  classical
  funext j
  cases j with
  | inl u => simp [Function.comp_def,clockWithoutSumEquiv,fillOffClock,offClockOne,u.property]
  | inr u => simp [Function.comp_def,clockWithoutSumEquiv,fillOffClock,offClockOne]

/-- Exact physical index specialization. No independence of the bad event
from the OFF coordinate is assumed, only rank-invariance for the rare tail. -/
theorem literal_off_one_rare_mass {I : Type*} [Fintype I] (off : I)
    (Bad : Set (I→ℝ))
    (hInv : ∀ (l : ℕ) (q : Fin l≃I) x y,
        x∈PriorityClockLaw.chamber q → y∈PriorityClockLaw.chamber q →
        (∀ a,x a≤1) → (∀ a,y a≤1) → x∈Bad → y∈Bad) :
    PriorityClockLaw.clockMeasure clockMeasure ((fillOffClock off 1) ⁻¹' Bad) ≤
      (Fintype.card I:ℝ≥0∞)*PriorityClockLaw.clockMeasure clockMeasure Bad := by
  classical
  let J := ClockWithout off
  let e := clockWithoutSumEquiv off
  let spread : (J⊕Unit→ℝ)→(I→ℝ) := fun x=>x ∘ e.symm
  let E := spread ⁻¹' Bad
  have hSpread : MeasurePreserving spread (PriorityClockLaw.clockMeasure clockMeasure)
      (PriorityClockLaw.clockMeasure clockMeasure) :=
    FirstRead.clock_marginal_embedding clockMeasure e.symm.toEmbedding
  have hOrd (l : ℕ) (q : Fin l≃(J⊕Unit)) (x : J⊕Unit→ℝ)
      (hx : x∈PriorityClockLaw.chamber q) :
      spread x∈PriorityClockLaw.chamber (q.trans e) := by
    change StrictMono (fun i => x (e.symm (e (q i))))
    simp only [Equiv.symm_apply_apply]
    exact hx
  have hInv' (q : Fin (Fintype.card J+1)≃(J⊕Unit)) (x y : J⊕Unit→ℝ)
      (hx : x∈PriorityClockLaw.chamber q) (hy : y∈PriorityClockLaw.chamber q)
      (hx1 : ∀ a,x a≤1) (hy1 : ∀ a,y a≤1) (h : x∈E) : y∈E :=
    hInv _ _ _ _ (hOrd _ q x hx) (hOrd _ q y hy)
      (fun a=>hx1 (e.symm a)) (fun a=>hy1 (e.symm a)) h
  have hMass := off_last_rare_transfer (Fintype.card J) rfl E hInv'
  have hPre : (fillOffClock off 1) ⁻¹' Bad=offClockOne ⁻¹' E := by
    ext x
    change fillOffClock off 1 x∈Bad ↔ spread (offClockOne x)∈Bad
    have hh := off_one_fill_coordinate_eq off x
    have heq : spread (offClockOne x)=fillOffClock off 1 x := by
      rw [←hh]
      ext a
      simp [spread,e,Function.comp_def]
    rw [heq]
  have hCard : Fintype.card I=Fintype.card J+1 := by
    simpa [J] using (Fintype.card_congr e).symm
  rw [hPre,hCard,Nat.cast_add,Nat.cast_one]
  let μ : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  have hLe : PriorityClockLaw.clockMeasure clockMeasure E≤μ Bad := by
    calc
      _ ≤ PriorityClockLaw.clockMeasure clockMeasure (spread ⁻¹' toMeasurable μ Bad) :=
        measure_mono (Set.preimage_mono (subset_toMeasurable μ Bad))
      _ = μ (toMeasurable μ Bad) :=
        hSpread.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
      _ = _ := measure_toMeasurable Bad
  exact hMass.trans (mul_le_mul_of_nonneg_left hLe (zero_le _))

#print axioms literal_off_one_rare_mass
end
end JSP960.TrueFourCycle
