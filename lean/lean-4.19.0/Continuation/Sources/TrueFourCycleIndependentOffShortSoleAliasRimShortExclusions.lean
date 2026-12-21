module

public import TrueFourCycleIndependentOffShortSoleAliasOldAbsoluteCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The rim readout of the actual anchor-preserving local moves.
Each edge and each physical face remain available for decoding. -/
def OffShortAliasRimTrace (x : ℕ) : ℕ→List ℕ→DegreeGateWord→Prop
  | _,[],[] => True
  | s,y::ys,(τ,e)::W => faceVerts τ={x,s,y} ∧ e=edge x y ∧ s≠y ∧
      OffShortAliasRimTrace x y ys W
  | _,_,_ => False

theorem off_short_alias_rim_trace_length (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s L W) : L.length=W.length := by
  induction L generalizing s W with
  | nil => cases W <;> simp_all [OffShortAliasRimTrace]
  | cons a L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at h
    | cons z W =>
      rcases z with ⟨τ,e⟩
      exact congrArg Nat.succ (ih a W h.2.2.2)

/-- The anchored literal step is reconstructed uniquely from two
consecutive rim positions. In particular distinct exits with one
move between them would immediately reread σ. -/
theorem off_short_alias_distinct_exit_single_impossible
    (x s t : ℕ) (σ τ : Offer) (e : Edge)
    (hσ : faceVerts σ={x,s,t})
    (h : OffShortAliasRimTrace x s [t] [(τ,e)])
    (hOmit : τ≠σ) : False :=
  hOmit (offer_eq_of_verts_eq (h.1.trans hσ.symm))

/-- On a common initial exit, the one-empty length-two return
would use one physical triangle twice, contrary to actual omission. -/
theorem off_short_alias_same_exit_two_return_impossible
    (x s y : ℕ) (τ υ : Offer) (e f : Edge)
    (h : OffShortAliasRimTrace x s [y,s] [(τ,e),(υ,f)])
    (hOmit : υ≠τ) : False := by
  apply hOmit
  apply offer_eq_of_verts_eq
  have h1 : faceVerts τ={x,s,y} := h.1
  have h2 : faceVerts υ={x,y,s} := h.2.2.2.1
  rw [h1,h2]
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

/-- Common exit with one positive step on each arm has the same raw
first local index, not merely an equal painted edge. The original
cut (which already uses one shared slot for σ) excludes it. -/
theorem off_short_alias_same_exit_two_single_readout
    (x s y : ℕ) (τ υ : Offer) (e f : Edge)
    (hL : OffShortAliasRimTrace x s [y] [(τ,e)])
    (hR : OffShortAliasRimTrace x s [y] [(υ,f)]) :
    (τ,e)=(υ,f) :=
  Prod.ext (offer_eq_of_verts_eq (hL.1.trans hR.1.symm)) (hL.2.1.trans hR.2.1.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
