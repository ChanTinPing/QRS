module

-- Unverified adjacent-OFF threshold-one specialization of the actual capped series.
public import TrueFourCycleHigherOffLiteralBirthSplit
public import TrueFourCycleActualMixedCappedPacket
@[expose] public section

/-! Turn the actual priced overshoot into the exact numerical
certificate used by the finite annealed cover. The fallen partial
job never contributes a new pivot index. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2800000 in
theorem adjacent_actual_single_excess_decoded
    {Root : Type*} {g : Graph} {os : List Offer} {B n W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (fallback : Fin Js.length)
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (hDepth : ∀ J ∈ Js, D+J.root.history.back.length ≤ B+1)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRootSeed : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeedPos : 0 < seed.card)
    (hRoots : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (x : OfferType os × Fin W → ℝ) (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ J : Fin Js.length, prio (Js.get J) = rawReplicaPriority os x (replica J))
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (hInduced : seed = within seen g.toFinset)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*1))) :
    let P := actualPresentation Root g os B hinit
    let xs := mixedTrace P D Js
    let cap := (2*a+15)*1
    let α := ((2*cap*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    1 ≤ (extraSnapshot P seed seen xs).card →
    ∃ (b : Fin (2*cap*(Js.length*D)+1)) (j : Fin 2)
      (code : CappedMixedShape n seed.card b.val j.val (1-j.val) cap Js.length)
      (S : DecodedCappedMixed b.val),
      decodeCappedMixed seed seen code = some S ∧
      S.support.card = seed.card+1+2*(b.val+1) ∧ S.support ⊆ g.toFinset ∧
      x ∈ cappedMixedEvent (g := g) seed seen B D fallback replica code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (cappedMixedEvent (g := g) (os := os) seed seen B D fallback replica code)).toReal ≤
        (1+2*d)^(4*cap)*α^b.val/(b.val.factorial : ℝ) := by
  intro P xs cap α hFull
  have hStart : (extraSnapshot P seed seen []).card < 1 := by
    rw [hInduced, higher_off_induced_seed_starts_empty]
    decide
  exact actual_mixed_capped_decoded_witness hinit D Js fallback roots hRootSet hRoot hDepth
    prio hPrio hInject seed seen hEnabled hRootSeed hCanon hBound hSeed hSeedPos hRoots
    offers hOffer hCap x replica hRaw a hSparse hInitial 1 hd hEta hLocal hStart hFull

#print axioms adjacent_actual_single_excess_decoded
end
end JSP960.TrueFourCycle
