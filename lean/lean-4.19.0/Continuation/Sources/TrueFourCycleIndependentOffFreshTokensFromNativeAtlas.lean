module

public import TrueFourCycleIndependentOffFreshAnchoredStreamLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offFreshPhysicalAnchoredReads (a : ℕ) : ℕ → List (Offer×ℕ) → Prop
  | _,[] => True
  | x,(τ,y)::L =>
    degreeGateThird (canonicalEdge a x) τ=y ∧
    canonicalEdge a y∈degreeGateFirstChildren (canonicalEdge a x) τ ∧
    offFreshPhysicalAnchoredReads a y L

/-- A legal terminal raw word supplies every positive candidate
used in its outward suffix. The single canonical atlas equivalence
decodes those raw tokens into the same formal tree. -/
theorem off_fresh_anchored_tokens_from_one_native_atlas
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (E : ↥S.roster ≃ ↥(degreeGateDirectRoster T d e p))
    (hE : ∀ t : ↥S.roster, degreeGateOfferAddress S hs t.1 t.2=(E t).1)
    (a : ℕ) (L : List (Offer×ℕ)) :
    ∀ (x : ℕ) (A : DegreeGateWord) (σ : Offer),
      offFreshPhysicalAnchoredReads (S.φ a) x L →
      (A++offFreshRawAnchoredWord (S.φ a) L,σ)∈degreeGateDirectRoster T d e p →
      offFreshAnchoredTokenStream S hs a x A L := by
  induction L with
  | nil => intro x A σ _ _; trivial
  | cons o L ih =>
    obtain ⟨τ,y⟩ := o
    intro x A σ hReads hNative
    obtain ⟨hThird,hChild,hTail⟩ := hReads
    let n := (A++offFreshRawAnchoredWord (S.φ a) ((τ,y)::L),σ)
    let q : DegreeGateWordOffer := (A,τ)
    have hAnc : DegreeGateStrictCone q n.1 := by
      refine ⟨canonicalEdge (S.φ a) y,offFreshRawAnchoredWord (S.φ a) L,?_⟩
      simp [n,q,offFreshRawAnchoredWord,List.append_assoc]
    let s : ↥(degreeGateDirectRoster T d e p) :=
      ⟨q,degree_gate_roster_ancestral T d e p n q hNative hAnc⟩
    let t := E.symm s
    have hT : degreeGateOfferAddress S hs t.1 t.2=(A,τ) := by
      rw [hE]
      exact congrArg (fun u : ↥(degreeGateDirectRoster T d e p)=>u.1) (E.apply_symm_apply s)
    refine ⟨⟨t.1,t.2,hT⟩,hThird,hChild,?_⟩
    apply ih y (A++[(τ,canonicalEdge (S.φ a) y)]) σ hTail
    simpa [offFreshRawAnchoredWord,List.append_assoc] using hNative

#print axioms off_fresh_anchored_tokens_from_one_native_atlas
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
