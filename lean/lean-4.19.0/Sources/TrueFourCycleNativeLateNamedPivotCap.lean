module

public import TrueFourCycleDecodedCappedMixedSeries
public import TrueFourCyclePreplantedStoppedPricedPacket
public import TrueFourCycleCappedMixedWitness
@[expose] public section

/-! A named pivot lies in a fixed finite declared roster.
Its late diagnostic can drop the pivot mark itself and reuse
the true preplanted stopped cap, which permits named internal
offers instead of disabling them. This file packages the
physical raw witness with the standard capped code. -/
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
theorem true_preplanted_mixed_cap_witness_for_named_pivot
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
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRootSeed : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
    (hSeed : seed ⊆ within seen g.toFinset) (hSeedPos : 0 < seed.card)
    (hRoots : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (x : OfferType os × Fin W → ℝ) (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ J : Fin Js.length, prio (Js.get J) = rawReplicaPriority os x (replica J))
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) (q : ℕ)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*q))) :
    let P := actualPresentation Root g os B hinit
    let xs := mixedTrace P D Js
    let cap := (2*a+15)*q
    let α := ((2*cap*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    (extraSnapshot P seed seen []).card < q →
    q ≤ (extraSnapshot P seed seen xs).card →
    ∃ (b : Fin (2*cap*(Js.length*D)+1)) (j : Fin (q+1))
      (code : CappedMixedShape n seed.card b.val j.val (q-j.val) cap Js.length)
      (S : DecodedCappedMixed b.val),
      decodeCappedMixed seed seen code = some S ∧
      S.support.card = seed.card+q+2*(b.val+1) ∧ S.support ⊆ g.toFinset ∧
      x ∈ cappedMixedEvent (g := g) seed seen B D fallback replica code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (cappedMixedEvent (g := g) (os := os) seed seen B D fallback replica code)).toReal ≤
        (1+2*d)^(4*cap)*α^b.val/(b.val.factorial : ℝ) := by
  intro P xs cap α hStart hFull
  obtain ⟨b,j,k,code,word,G,M,X,hSize,hJ,hJK,_,hCode,hCard,hX,hDepthCap,hCert,hMass⟩ :=
    preplanted_stopped_capped_priced_packet hinit D Js fallback roots hRootSet hRoot hDepth
      prio hPrio hInject seed seen hKinds hRootSeed hCanon hBound hSeed hSeedPos hRoots
      offers hOffer hCap x replica hRaw a hSparse hInitial q hd hEta hLocal xs List.prefix_rfl hStart hFull
  have hk : k = q-j := by omega
  subst k
  let i : Fin (2*cap*(Js.length*D)+1) := ⟨b,Nat.lt_succ_of_le hDepthCap⟩
  let l : Fin (q+1) := ⟨j,by omega⟩
  let C : CappedMixedShape n seed.card i.val l.val (q-l.val) cap Js.length := (code,word)
  let S : DecodedCappedMixed i.val := ⟨G,M,X,hSize⟩
  have hDecoded : decodeCappedMixed seed seen C = some S := by
    unfold decodeCappedMixed
    change (decodeCappedShape seed seen code).bind
      (fun (G,M,X) => if h : G.shapeBan.card = b then some ⟨G,M,X,h⟩ else none) = some S
    rw [hCode]
    change (if h : G.shapeBan.card = b then some ⟨G,M,X,h⟩ else none) = some S
    rw [dite_eq_left hSize]
  have hE : cappedMixedEvent (g := g) (os := os) seed seen B D fallback replica C =
      {y | mixedPairCertificate (g := g) G seed M B D
          (decodeMixedJobWord G hSize fallback word) replica y} := by
    unfold cappedMixedEvent
    rw [hDecoded]
  refine ⟨i,l,C,S,hDecoded,hCard,hX,?_,?_⟩
  · rw [hE]
    exact hCert
  · rw [hE]
    exact hMass

end
end JSP960.TrueFourCycle
