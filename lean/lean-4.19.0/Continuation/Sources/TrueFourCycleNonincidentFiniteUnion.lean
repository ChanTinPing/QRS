module

public import TrueFourCycleNonincidentCanonicalSupport
public import TrueFourCycleNonincidentPaidFullSum
public import TrueFourCycleCanonicalSeedSixModerateUnion
public import TrueFourCycleNativeSeedDirtyMass
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- Direct union over all canonical word codes and their skip rosters.
This uses a fixed physical support even when the eligible suffix roster
varies with the sampled accepted prefix. -/
theorem nonincident_canonical_fiber_mass
    {H : Type*} {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (Q : OutcomeLaw H) (ν : ∀ h,Measure (X h)) (hν : ∀ h,IsFiniteMeasure (ν h))
    (start : Offer) (seen : List ℕ) (seed : Finset Edge) (n ℓ b d : ℕ)
    (host : H→Graph) (good : H→Bool)
    (A : ∀ h,Set (X h)) (F : NonincidentPaidCode n ℓ b d→∀ h,Set (X h))
    (p C θ : ℝ) (hp : 0≤p) (hp1 : p≤1) (hC : 1≤C) (hθ : 0≤θ)
    (hWitness : ∀ h∈Q.outcomes,∀ x∈A h,
      ∃ c : NonincidentPaidCode n ℓ b d, x∈F c h ∧
        good h=true ∧ nonincidentCanonicalSupport seed start seen c⊆(host h).toFinset ∧
        seed.card+2*(ℓ-b)+1≤(nonincidentCanonicalSupport seed start seen c).card)
    (hSpread : ∀ c : NonincidentPaidCode n ℓ b d,
      prob Q (fun h=>good h && decide
        (nonincidentCanonicalSupport seed start seen c⊆(host h).toFinset))
        ≤p^(nonincidentCanonicalSupport seed start seen c).card)
    (hPay : ∀ c : NonincidentPaidCode n ℓ b d,∀ h∈Q.outcomes,
      (ν h (F c h)).toReal≤C^c.2.val.card*θ^ℓ/(ℓ.factorial:ℝ)) :
    mixedClockMass Q ν A ≤
      ((((3:ℕ)^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b))*((d+1)*(ℓ+1)^d):ℕ):ℝ)*
        (p^(seed.card+2*(ℓ-b)+1)*(C^d*θ^ℓ/(ℓ.factorial:ℝ))) := by
  classical
  let K := NonincidentPaidCode n ℓ b d
  let S := nonincidentCanonicalSupport (n:=n) (ℓ:=ℓ) (b:=b) (d:=d) seed start seen
  let C' (c : K) (h : H) : Set (X h) :=
    {x | x∈F c h ∧ good h=true ∧ S c⊆(host h).toFinset ∧
        seed.card+2*(ℓ-b)+1≤(S c).card}
  let ok (c : K) (h : H) := good h && decide (S c⊆(host h).toFinset)
  let U := C^d*θ^ℓ/(ℓ.factorial:ℝ)
  have hU : 0≤U := by dsimp [U]; positivity
  have hPart := mixed_clock_cover Q ν hν A C' ok
    (fun c=>if seed.card+2*(ℓ-b)+1≤(S c).card then U else 0)
    hWitness (fun c h x hx=>by simp [ok,hx.2.1,hx.2.2.1]) (by
      intro c h hh _
      by_cases hs : seed.card+2*(ℓ-b)+1≤(S c).card
      · simp only [if_pos hs]
        letI := hν h
        apply (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (show C' c h⊆F c h from fun _ hx=>hx.1))).trans
        apply (hPay c h hh).trans
        dsimp [U]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hC ((mem_forwardOmissionChoices _ _ _).mp c.2.property)
      · have he : C' c h=∅ := Set.eq_empty_iff_forall_not_mem.mpr
          (fun x hx=>hs hx.2.2.2)
        simp [hs,he])
  have hCard := nonincident_paid_code_count n ℓ b d
  calc
    _ ≤ ∑ _w : K,p^(seed.card+2*(ℓ-b)+1)*U := by
      refine hPart.trans (Finset.sum_le_sum fun c _=>?_)
      dsimp only
      split_ifs with hs
      · exact mul_le_mul_of_nonneg_right
          ((hSpread c).trans (pow_le_pow_of_le_one hp hp1 hs)) hU
      · simp
        positivity
    _ = (Fintype.card K:ℝ)*(p^(seed.card+2*(ℓ-b)+1)*U) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

/-- Exhaustion of the actual ideal-padded raw event. The same measurable
event family is integrated over the genuine finite accepted-prefix tape;
no independence between its cases is asserted. -/
theorem nonincident_cover_mass_three_cases
    {H I : Type*} {X : H→Type*} [∀ h,MeasurableSpace (X h)] [Fintype I]
    (Q : OutcomeLaw H) (ν : ∀ h,Measure (X h)) (hν : ∀ h,IsFiniteMeasure (ν h))
    (bad rawFail overflow : ∀ h,Set (X h))
    (goodShape : I→∀ h,Set (X h))
    (hCover : ∀ h∈Q.outcomes, bad h⊆rawFail h∪(overflow h∪⋃ i,goodShape i h)) :
    mixedClockMass Q ν bad ≤ mixedClockMass Q ν rawFail+
      mixedClockMass Q ν overflow+(∑ i,mixedClockMass Q ν (goodShape i)) := by
  let union (h : H) := rawFail h∪(overflow h∪⋃ i,goodShape i h)
  have hm : mixedClockMass Q ν bad≤mixedClockMass Q ν union := by
    unfold mixedClockMass
    exact Finset.sum_le_sum fun h hh=>mul_le_mul_of_nonneg_left (by
      letI := hν h
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hCover h hh)))
      (Q.weight_nonneg h hh)
  refine hm.trans ((mixedClockMass_union_le Q ν hν rawFail _).trans ?_)
  rw [add_assoc]
  exact add_le_add_left ((mixedClockMass_union_le Q ν hν overflow _).trans
    (add_le_add_left (mixedClockMass_finite_iUnion_le Q ν hν goodShape) _)) _

end
end JSP960.TrueFourCycle
