module

public import TrueFourCycleCanonicalBraceInputs
@[expose] public section

/-! The literal first signed covariance brace, with its true six
sweeps, supplies the marked-series witness whenever its active bit
is nonzero and its geometric diagnostic has the specified positive
excess. No logical-replay or clock condition remains at this endpoint
other than the common raw-depth/atomlessness cut and local cavity
calibration. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def sixBracePickAtOffer {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (fallback : Fin d) (T : Offer) :
    Fin 6 → Offer → Fin 2 :=
  sixBracePick label (if h : T ∈ os.toFinset then label.symm ⟨T,h⟩ else fallback)

@[simp] theorem sixBracePickAtOffer_apply {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (fallback i : Fin d) :
    sixBracePickAtOffer label fallback (label i).val = sixBracePick label i := by
  simp [sixBracePickAtOffer,(label i).property]

set_option maxHeartbeats 2900000 in
theorem actual_six_brace_active_series_witness
    {Root : Type*} {g : Graph} {os : List Offer} {B q : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (label : Fin q ≃ OfferType os) (i : Fin q)
    (x : OfferType os × Fin 2 → ℝ) (hX : Function.Injective x)
    (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) (k : ℕ)
    (seen : Finset ℕ)
    (ha : coversFocus seen (physicalCall a).focus)
    (hb : coversFocus seen (physicalCall b).focus)
    (hc : coversFocus seen (physicalCall c).focus)
    (haP : (physicalCall a).parent = none)
    (hbP : (physicalCall b).parent = none)
    (hcP : (physicalCall c).parent = none)
    (haDepth : k+a.history.back.length ≤ B+1)
    (hbDepth : k+b.history.back.length ≤ B+1)
    (hcDepth : k+c.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (haS : (physicalCall a).focus ⊆ seed) (hbS : (physicalCall b).focus ⊆ seed)
    (hcS : (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin offers (rawReplicaPriority os x pick) k)
    (n sparsity jCap : ℕ) (hSparse : ∀ U, (within U seed).card ≤ sparsity*U.card)
    (hInitial : seen.card ≤ 2*seed.card)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B k d eta (2+2*((2*sparsity+15)*jCap))) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let hx := actual_brace_trace_chronological_causal P label i (braceTape label x)
      a b c t₁ t₂ t₃ seen k ha hb hc
    let L := hx.1.birthLog P hHost hCanon hSeed
    let j := L.extra.card
    let cap := 2*sparsity+15
    let α := ((2*(cap*j)*6:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let A := queryClock label (hybrid (braceTape label x) q) ∘ P.kind
    let A' := queryClock label (hybrid (pointSwap i (braceTape label x)) q) ∘ P.kind
    (scannerVisits (P.catalog ∘ P.next) A k t₁ (P.catalog a)).2 ≠
      (scannerVisits (P.catalog ∘ P.next) A' k t₁ (P.catalog a)).2 →
    (∀ u, L.label u < n) → 0 < j → j ≤ jCap →
    ∃ (b₀ : Fin (2*(cap*j)*(6*k)+1))
      (code : StampedMixedShape n seed.card b₀.val j cap 6) (S : DecodedMixedStamp b₀.val),
      decodeMixedStamp seed seen code = some S ∧ S.pivot = (label i).val ∧
      (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*b₀.val ∧
      S.shape.decodedScaffold seed S.extras ⊆ g.toFinset ∧
      x ∈ stampedMixedEvent (g := g) (os := os) seed seen B k 0 (sixBracePickAtOffer label i) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (stampedMixedEvent (g := g) (os := os) seed seen B k 0 (sixBracePickAtOffer label i) code)).toReal ≤
        (1+2*d)^(4*(cap*j))*α^b₀.val/(b₀.val.factorial : ℝ) := by
  intro P hHost hx L j cap α A A' hActive hLabel hj hjCap
  let Js := actualSixCanonicalJobs hinit label i x a b c t₁ t₂ t₃
  let S : Set (Call Root g os B) := {z | z = a ∨ z = b ∨ z = c}
  have hJobRoot (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      J.root ∈ S := by
    simp only [Js,actualSixCanonicalJobs,mixedActualBraceJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S]
  have hSeen (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      coversFocus seen (physicalCall J.root).focus := by
    obtain h | h | h := hJobRoot J hJ
    · rw [h]; exact ha
    · rw [h]; exact hb
    · rw [h]; exact hc
  have hParent (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      (physicalCall J.root).parent = none := by
    obtain h | h | h := hJobRoot J hJ
    · exact h ▸ haP
    · exact h ▸ hbP
    · exact h ▸ hcP
  have hDep (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J ∈ Js) :
      k+J.root.history.back.length ≤ B+1 := by
    obtain h | h | h := hJobRoot J hJ
    · exact h ▸ haDepth
    · exact h ▸ hbDepth
    · exact h ▸ hcDepth
  have hSeedRoot (z : Call Root g os B) (hz : z ∈ S) : (physicalCall z).focus ⊆ seed := by
    obtain rfl | rfl | rfl := hz <;> assumption
  obtain ⟨hPrio,hInj,hRawCap,hGet⟩ :=
    canonical_six_recipe_all_inputs hinit label i x a b c t₁ t₂ t₃ hX offers k hCap
  obtain ⟨left,right,hL,hR,path,hPath⟩ :=
    actual_six_brace_nonzero_has_pivotal_path P label i x a b c t₁ t₂ t₃ k hActive
  have hResolved (m : Fin Js.length) :
      canonicalJobPriority (Js.get m) =
        rawReplicaPriority os x (sixBracePickAtOffer label i (label i).val m) := by
    rw [sixBracePickAtOffer_apply]
    exact hGet m
  exact actual_mixed_pivotal_series_witness hinit k seen Js ⟨0,by change 0 < 6; decide⟩ S hJobRoot hSeen hParent
    canonicalJobPriority hPrio hInj hDep hCanon seed hSeed hEnabled hSeedRoot offers hOffer hRawCap
    x (sixBracePickAtOffer label i) left right a t₁ hL hR (label i).val hResolved path hPath
    n sparsity jCap hSparse hInitial hd hEta hLocal hLabel hj hjCap

end
end JSP960.TrueFourCycle

