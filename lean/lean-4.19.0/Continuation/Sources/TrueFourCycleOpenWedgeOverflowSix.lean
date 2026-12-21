module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOverflowSeries
public import TrueFourCycleCappedMixedWitness
public import TrueFourCycleCappedMixedInitial
public import TrueFourCycleActualSixBraceWitness
@[expose] public section

/-! Specialize the genuine priced overflow slice to the literal six
queries of the signed three-root telescope. The cap is valid
before as well as after the active pivot is read. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2900000 in
theorem actual_six_brace_high_excess_real_parent_decoded_witness
    {Root : Type*} {g : Graph} {os : List Offer} {B d₀ : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (label : Fin d₀ ≃ OfferType os) (i : Fin d₀)
    (x : OfferType os × Fin 2 → ℝ) (hX : Function.Injective x)
    (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) (D : ℕ)
    (seen : Finset ℕ)
    (ha : coversFocus seen (physicalCall a).focus)
    (hb : coversFocus seen (physicalCall b).focus)
    (hc : coversFocus seen (physicalCall c).focus)
    (haP : (physicalCall a).parent = none)
    (hbP : (physicalCall b).parent = none)
    (hcP : (physicalCall c).parent = none)
    (haDepth : D+a.history.back.length ≤ B+1)
    (hbDepth : D+b.history.back.length ≤ B+1)
    (hcDepth : D+c.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeed3 : seed.card = 3)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (haS : (physicalCall a).focus ⊆ seed) (hbS : (physicalCall b).focus ⊆ seed)
    (hcS : (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin offers (rawReplicaPriority os x pick) D)
    (n sparsity : ℕ) (hSparse : ∀ U, (within U seed).card ≤ sparsity*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedRealParentPairUpper g os B D d eta (2+2*((2*sparsity+15)*40))) :
    let P := actualPresentation Root g os B hinit
    let Js := actualSixCanonicalJobs hinit label i x a b c t₁ t₂ t₃
    let cap := (2*sparsity+15)*40
    let α := ((2*cap*6 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    40 ≤ (extraSnapshot P seed seen (mixedTrace P D Js)).card →
    ∃ (r : Fin (2*cap*(6*D)+1)) (j : Fin 41)
      (code : CappedMixedShape n seed.card r.val j.val (40-j.val) cap 6)
      (S : DecodedCappedMixed r.val),
      decodeCappedMixed seed seen code = some S ∧
      S.support.card = seed.card+40+2*(r.val+1) ∧ S.support ⊆ g.toFinset ∧
      x ∈ cappedMixedEvent (g := g) seed seen B D 0 (sixBracePick label i) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (cappedMixedEvent (g := g) (os := os) seed seen B D 0 (sixBracePick label i) code)).toReal ≤
        (1+2*d)^(4*cap)*α^r.val/(r.val.factorial : ℝ) := by
  intro P Js cap α hFull
  let S : Set (Call Root g os B) := {z | z = a ∨ z = b ∨ z = c}
  have hJobRoot (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      J.root ∈ S := by
    simp only [Js,actualSixCanonicalJobs,mixedActualBraceJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [S]
  have hSeen (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      coversFocus seen (physicalCall J.root).focus := by
    obtain h|h|h := hJobRoot J hJ
    · rw [h]; exact ha
    · rw [h]; exact hb
    · rw [h]; exact hc
  have hParent (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      (physicalCall J.root).parent = none := by
    obtain h|h|h := hJobRoot J hJ
    · exact h ▸ haP
    · exact h ▸ hbP
    · exact h ▸ hcP
  have hDepth (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      D+J.root.history.back.length ≤ B+1 := by
    obtain h|h|h := hJobRoot J hJ
    · exact h ▸ haDepth
    · exact h ▸ hbDepth
    · exact h ▸ hcDepth
  have hSeedRoot (z : Call Root g os B) (hz : z ∈ S) : (physicalCall z).focus ⊆ seed := by
    obtain rfl|rfl|rfl := hz <;> assumption
  obtain ⟨hPrio,hInj,hRawCap,hGet⟩ :=
    canonical_six_recipe_all_inputs hinit label i x a b c t₁ t₂ t₃ hX offers D hCap
  exact actual_mixed_capped_real_parent_decoded_witness hinit D Js ⟨0,by change 0 < 6; decide⟩ S hJobRoot hParent hDepth
    canonicalJobPriority hPrio hInj seed seen hEnabled hSeedRoot hCanon hBound hSeed
    (by omega) hSeen offers hOffer hRawCap x (sixBracePick label i) hGet
    sparsity hSparse hInitial 40 hd hEta hLocal
    (true_three_seed_initial_below_forty P seen seed hSeed3 hInitial) hFull

end
end JSP960.TrueFourCycle
