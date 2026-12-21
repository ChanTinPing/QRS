module

public import TrueFourCycleActualMixedSupportCap
public import BookJointSurvivalPricedNormal
@[expose] public section

/-! Numerical reduced host scaffold for a genuine mixed signed ledger.
This is the structural count used before the weighted marked
probability bound; the scaffold is not conditioned to conform. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_mixed_numeric_scaffold {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hInit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hJ : 0 < Js.length)
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (D a n : ℕ) (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (hSparse : ∀ U, (within U seed).card ≤ a*U.card) (hInitial : seen.card ≤ 2*seed.card) :
    let P := actualPresentation Root g os B hInit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hInit T hT)) f (mem_faceEdges.mp hf))
    let H := mixedTrace_chronology P k Js seen hSeen
    let L := H.birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    (∀ i, L.label i < n) → 0 < j →
    ∃ (code : NumericShapeCode n seed.card b j (2*a+12)) (G : LabelledPlane PhysicalShapeNode),
      decodeNumericShape seed seen code = some (G,L.extra,M) ∧
      (G.decodedScaffold seed L.extra).card = seed.card+j+2*b ∧
      G.decodedScaffold seed L.extra ⊆ g.toFinset ∧
      b ≤ (4*a+24)*j*(Js.length*D) ∧
      ∀ e ∈ g.toFinset, (incidence G.shapeBan e).card ≤ 2+(4*a+24)*j := by
  classical
  dsimp only
  let P := actualPresentation Root g os B hInit
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hInit T hT)) f (mem_faceEdges.mp hf))
  let H := mixedTrace_chronology P k Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  let M := L.repairMarks offers
  let xs := mixedTrace P k Js
  intro hL hj
  obtain ⟨F,code,hF,hCode⟩ := L.actual_numeric_shape offers a hSparse hL hInitial hj
  let G := F.mapNodes L.visibleShapeNode
  have hC : G.decodedScaffold seed L.extra = L.scaffold (L.retainedBirths M) L.extra :=
    L.decodedScaffold_eq M F L.extra hF
  have hCard : (G.decodedScaffold seed L.extra).card =
      seed.card+L.extra.card+2*(L.retainedBirths M).card := by
    rw [hC,L.scaffold_exact_card _ Finset.Subset.rfl]
    rfl
  have hIn : G.decodedScaffold seed L.extra ⊆ g.toFinset := by
    rw [hC]
    exact L.scaffold_in_host _ Finset.Subset.rfl
  let ty := actualBirthType hInit seen xs
  have hTy := canonical_actual_birth_verts hInit hHost H hCanon hSeed
  have hTyHost := actualBirthTypes_host P H
  have hOrient := canonical_birthLog_ordered hInit hHost H hCanon hSeed
  have hCap' := actual_mixed_retained_birth_count P k seen Js hJ roots hRootSet hSeen hRoot prio
    hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer D hCap ty hTy
    (fun i => hOffer _ (hTyHost i))
  have hCount : (L.retainedBirths M).card ≤ (4*a+24)*L.extra.card*(Js.length*D) := by
    refine hCap'.trans (Nat.mul_le_mul_right _ ?_)
    have hMR := L.repairMarks_card offers a hSparse
    exact (Nat.mul_le_mul_left 2 hMR).trans_eq (by ring)
  have hB := L.shapeBan_eq M F hF hOrient ty hTy
  refine ⟨code,G,hCode,hCard,hIn,hCount,?_⟩
  intro e _
  rw [hB]
  exact L.repair_banned_incidence_le offers ty hTy a hSparse e

end
end JSP960.TrueFourCycle

