module

public import BookJointSurvivalShapeClockOrder
@[expose] public section

/-! The completed positive-extra branch is covered by actual members of
the finite numeric certificate envelope. The three necessary
conditions below are all functions of the code and the physical tape. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation

def decodedCertificateGood {g : Graph} {os : List Offer}
    (G : LabelledPlane PhysicalShapeNode) (seed marks : Finset Edge)
    (D B : ℕ) (t : ℝ) (prio : Offer → ℝ) : Prop :=
  G.shapeClockOrder marks prio ∧
  certifiedFiber (J := {q // q ∈ G.shapeRequests seed marks})
    (Addr := fun _ => Address Unit g (trimOffers os G.shapeBan) B)
    (fun q (_ : Unit) => (shapeReplayScanner G B D (shapeRequestTime prio t q.val) q.val).run
      (fun o => prio o.2.val))
    (fun p => p.2.2.val) ()

set_option maxHeartbeats 1600000 in
theorem canonical_completed_numeric_certificate
    {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (hPrio : Function.Injective (fun z : OfferType os => prio z.val))
    (D : ℕ) (t : ℝ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hRootParent : ∀ c ∈ cs, (physicalCall c).parent = none)
    (hCompleteRoots : ∀ e ∈ seed, ∃ c ∈ cs, (physicalCall c).focus = {e} ∧
      (physicalCall c).parent = none)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hNo : ∀ c ∈ cs, ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c t)
    (hPass : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).2 = true)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers)
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let xs := (timedBook get catalog nextCall D t cs).1
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H : Chronology P₀ seen xs := timedBook_safe P₀ get D t cs seen hRoots
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers
    let r := seed.card
    let b := (V.retainedBirths M).card
    let j := V.extra.card
    let c := 2*a+12
    (∀ i, V.label i < n) → 0 < j →
    ∃ (code : NumericShapeCode n r b j c) (G : LabelledPlane PhysicalShapeNode),
      decodeNumericShape seed seen code = some (G,V.extra,M) ∧
      (G.decodedScaffold seed V.extra).card = r+j+2*b ∧
      G.decodedScaffold seed V.extra ⊆ g.toFinset ∧
      decodedCertificateGood (g := g) (os := os) G seed M D B t prio := by
  classical
  intro P₀ get xs hHost H V M r b j c hL hJ
  obtain ⟨F,code,hF,hCode⟩ := V.actual_numeric_shape offers a hSparse hL hInitial hJ
  let G := F.mapNodes V.visibleShapeNode
  have hC : G.decodedScaffold seed V.extra = V.scaffold (V.retainedBirths M) V.extra :=
    V.decodedScaffold_eq M F V.extra hF
  have hCard : (G.decodedScaffold seed V.extra).card = r+j+2*b := by
    rw [hC,V.scaffold_exact_card _ Finset.Subset.rfl]
    rfl
  have hIn : G.decodedScaffold seed V.extra ⊆ g.toFinset := by
    rw [hC]
    exact V.scaffold_in_host _ Finset.Subset.rfl
  have hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++[] :=
    (List.append_nil xs).symm
  have hOrd := canonical_decoded_clock_order hinit prio D t cs seed seen hCanon hSeed hEnabled
    hRoots hRootSeed hRootParent hPref offers hO F hF
  have hChecks := canonical_actual_decoded_checks hinit prio hPrio D t cs seed seen hCanon hSeed
    hEnabled hRoots hRootSeed hCompleteRoots hDistinct hDepth hNo hPass offers hO F hF
  exact ⟨code,G,hCode,hCard,hIn,hOrd,hChecks⟩

end JSP960.BookJointSurvival.Timeline
