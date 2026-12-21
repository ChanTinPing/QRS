module

public import TrueFourCycleNonincidentNativeConfig
public import TrueFourCycleNonincidentFixedOffRosterMass
public import TrueFourCycleNativeTerminalRate
public import TrueFourCycleNativeTerminalPhysicalEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open JSP960.BookJointSurvival MeasureTheory Filter Set
open scoped BigOperators Classical
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem proof_indexed_off_projection_upper {I J : Type*} [Fintype I] [Fintype J]
    (e : J↪I) (off : I) (j : J) (h : e j=off) (S : Set (ClockWithout j→ℝ)) :
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ClockWithout off→ℝ | (fun t : ClockWithout j=>x
        ⟨e t.val,fun he=>t.property (e.injective (he.trans h.symm))⟩)∈S} ≤
      PriorityClockLaw.clockMeasure clockMeasure S := by
  subst off
  exact restrict_off_clock_outer_mass_le e j S

set_option maxHeartbeats 1200000 in
/-- Applies the actual conditional clock price after observing a good
host; the same expression is used in every finite canonical fiber.
The numeric support probability is paid by the separate prefix spread
argument and is never a premise of this local law. -/
theorem eventually_nonincident_native_local_pay :
    ∀ᶠ n : ℕ in atTop,∀ {g : Graph} {z : Offer} {seed : Finset Edge} {y : ℕ}
      (hz : z∈physicalCompleteOffers n)
      (H : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
      (hLive : Eligible g z) (e f : HostEdge g)
      (hf : f.val∈faceEdges z) (hy : y∉faceVerts z)
      (hyE : y=e.val.1 ∨ y=e.val.2)
      (hSeed : seed⊆within (faceVerts z∪{y}) g.toFinset)
      (hFour : ({e.val.1,e.val.2,f.val.1,f.val.2}:Finset ℕ).card=4)
      (ℓ b : ℕ) (c : NonincidentPaidCode n ℓ b 1520),
      let K := real_nonincident_native_config hz H hLive e f hf hy hyE hSeed hFour
      let off : OfferType (physicalCompleteOffers n).toList × Bool := (⟨z,by simpa using hz⟩,false)
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let β := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2
      ((PriorityClockLaw.clockMeasure clockMeasure)
          {x : ClockWithout off→ℝ | K.localTape x∈
            nonincidentCanonicalFiber K.init K.label K.pivot k k 38 (faceVerts z∪{y}).toList c}).toReal≤
        (1+2*D)^c.2.val.card*(β*timeBudget D)^ℓ/(ℓ.factorial:ℝ) := by
  filter_upwards [eventually_native_masked_forward_fixed_off_roster_mass native_c4_cut_a_pos
    native_c4_cut_a_thin,native_terminal_integer_bounds] with n hPrice hN
  intro g z seed y hz H hLive e f hf hy hyE hSeed hFour ℓ b c K off k D β
  classical
  obtain ⟨hD,_,_,_,_,hk,_,_,_,_⟩ := hN
  let full := suffixCatalog (physicalCompleteOffers n) g
  have hFull (T : Offer) (hT : T∈full) : Eligible g T :=
    c4_suffix_catalog_eligible _ _ T hT
  have hIncluded : K.os.toFinset⊆full.toFinset := by
    intro T ht
    exact List.mem_toFinset.mpr ((native_nonincident_mask_mem _ _ _ _).mp (List.mem_toFinset.mp ht)).1
  have hRoots : (faceVerts z∪{y}).card≤4 := by
    exact (Finset.card_union_le _ _).trans (by simp [faceVerts_card])
  have hMask (u : CutEdge g) : (incidence (full.toFinset\K.os.toFinset) u.val).card≤4 :=
    native_nonincident_mask_removed_rows full _ z hRoots u.val
  have hPool := H.full_pool
  have hD' : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    simpa only [wheel_completeMass_choose,lowerCommonSteps,sharedCutEta] using
      lowerCommonD_matches_wheelDensity n
  have hRows : ∀ u∈g.toFinset,
      |((edgeHitChoices full.toFinset u).card:ℝ)-D|≤(n:ℝ)^(-nativeC4CutA)*D := by
    intro u hu
    simpa [full,suffixCatalog,D] using H.live u hu
  let seen := (faceVerts z∪{y}).toList
  let E := (fillOffClock (K.label K.pivot,false) 1) ⁻¹'
    nonincidentCanonicalFiber K.init K.label K.pivot k k 38 seen c
  have hR := proof_indexed_off_projection_upper K.embed off (K.label K.pivot,false) K.offType E
  have hR' : (PriorityClockLaw.clockMeasure clockMeasure)
      {x : ClockWithout off→ℝ | K.localTape x∈nonincidentCanonicalFiber K.init K.label K.pivot k k 38 seen c} ≤
      (PriorityClockLaw.clockMeasure clockMeasure) E := by
    convert hR using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
  apply (ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _) hR').trans
  change ((PriorityClockLaw.clockMeasure clockMeasure) E).toReal≤_
  unfold E nonincidentCanonicalFiber
  split
  · simp
    have hS : 0 ≤ timeBudget D := by
      unfold timeBudget
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    positivity
  · rename_i A hA
    -- Physical endpoint data is on the canonical accepted cut.
    have hC : ∀ u∈g.toFinset,u.1<u.2 := fun u hu=>H.canonical u (List.mem_toFinset.mp hu)
    have hW := H.wheels
    have h := hPrice g full K.os hFull K.init K.m K.label K.pivot k k
      (faceVerts (K.label K.pivot).val) 38 ℓ hIncluded hPool hMask hC H.bounded
      (by simpa only [hD'] using hRows) (by simpa [lowerCommonM₀,lowerCommonSteps,sharedCutEta] using hW)
      (by rw [←hD']; linarith) (by simpa only [←hD'] using hk) le_rfl
        (A.map (Prod.mk .left)) c.2.val
    simpa only [←hD'] using h

end
end JSP960.TrueFourCycle
