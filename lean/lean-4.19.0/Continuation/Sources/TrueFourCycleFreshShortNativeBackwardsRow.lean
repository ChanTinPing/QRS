module

public import TrueFourCycleFreshShortBackwardMarkedSeries
public import TrueFourCycleIndependentOffSameCutStoppedGate
public import BookPrivateCavityPhysicalLinkDrift
public import TrueFourCycleIndependentOffFreshNativeTipCount
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def offFreshShortBackwardChildren (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (R : Finset (CutFace T)) :
    Finset (Sigma (fun _ : CutFace T=>CutEdge G)) :=
  R.sigma (fun τ=>(physicalFace G T hw τ).erase e)

theorem off_fresh_short_backward_child_card (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (R : Finset (CutFace T))
    (hR : ∀ τ∈R,e∈physicalFace G T hw τ) :
    (offFreshShortBackwardChildren G T hw e R).card=2*R.card := by
  rw [offFreshShortBackwardChildren,Finset.card_sigma]
  calc
    _ = ∑ _τ∈R,2 := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [Finset.card_erase_of_mem (hR τ hτ),physicalFace_card]
    _ = _ := by simp [Nat.mul_comm]

/-- On a fixed genuine edge resource, distinct eligible offers
cannot have the same third physical label. Each branch has
two distinct children; the only factor 2 is the retained choice. -/
theorem off_fresh_short_backward_forbidden_row_card
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (R : Finset (CutFace T)) (F : Finset ℕ)
    (hR : ∀ τ∈R,e∈physicalFace G T hw τ) :
    (offFreshShortBackwardChildren G T hw e
      (R.filter (fun τ=>degreeGateThird e.val τ.val∈F))).card≤2*F.card := by
  let R' := R.filter (fun τ=>degreeGateThird e.val τ.val∈F)
  have hR' : ∀ τ∈R',e∈physicalFace G T hw τ := fun τ hτ=>hR τ (Finset.mem_filter.mp hτ).1
  change (offFreshShortBackwardChildren G T hw e R').card≤_
  rw [off_fresh_short_backward_child_card G T hw e R' hR']
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun τ=>degreeGateThird e.val τ.val)
  · intro τ hτ
    exact (Finset.mem_filter.mp hτ).2
  · intro τ hτ σ hσ hEq
    apply Subtype.ext
    exact degree_gate_offer_third_injective _ _ _
      (mem_faceEdges.mp ((mem_physicalFace G T hw τ e).mp (hR' τ hτ)))
      (mem_faceEdges.mp ((mem_physicalFace G T hw σ e).mp (hR' σ hσ))) hEq

def offFreshShortBackwardIncident (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) : Finset (CutFace T) :=
  T.attach.filter (fun τ=>e∈physicalFace G T hw τ)

theorem off_fresh_short_backward_incident_card (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) :
    (offFreshShortBackwardIncident G T hw e).card=(edgeHitChoices T e.val).card := by
  let R := offFreshShortBackwardIncident G T hw e
  let f (τ : CutFace T) := τ.val
  have hImg : R.image f=edgeHitChoices T e.val := by
    ext τ
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      have hh := (mem_physicalFace G T hw q e).mp (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨q.property,by
        simpa only [f,mem_offerEdges,mem_faceEdges] using hh⟩
    · intro h
      obtain ⟨hT,hE⟩ := Finset.mem_filter.mp h
      let q : CutFace T := ⟨τ,hT⟩
      apply Finset.mem_image.mpr
      refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,?_⟩,rfl⟩
      apply (mem_physicalFace G T hw q e).mpr
      simpa only [q,mem_offerEdges,mem_faceEdges] using hE
  rw [←hImg,Finset.card_image_of_injOn]
  intro x _ y _ h
  exact Subtype.ext h

theorem off_fresh_short_actual_backward_row_card (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) :
    (offFreshShortBackwardChildren G T hw e (offFreshShortBackwardIncident G T hw e)).card =
      2*(edgeHitChoices T e.val).card := by
  rw [off_fresh_short_backward_child_card]
  · rw [off_fresh_short_backward_incident_card]
  · exact fun τ hτ=>(Finset.mem_filter.mp hτ).2

/-- Actual whole-row and forbidden-row budgets on the identical
frozen good prefix. The moving BFL rate is not needed for this
coarse positive row bound. -/
theorem off_fresh_short_same_native_backward_budgets
    (N i : ℕ) (G : Graph) (hG : offDeepWheelGood N i G)
    (e : CutEdge G) (F : Finset ℕ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(Finset.mem_filter.mp h).2
    let R := offFreshShortBackwardIncident G T hw e
    let D := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    ((offFreshShortBackwardChildren G T hw e R).card:ℝ)≤2*(1+δ)*D ∧
      (offFreshShortBackwardChildren G T hw e
        (R.filter (fun τ=>degreeGateThird e.val τ.val∈F))).card≤2*F.card := by
  intro T hw R D δ
  refine ⟨?_,off_fresh_short_backward_forbidden_row_card G T hw e R F
    (fun τ hτ=>(Finset.mem_filter.mp hτ).2)⟩
  have h := (abs_le.mp (hG.1.1.2.2 e.val e.property)).2
  change ((edgeHitChoices T e.val).card:ℝ)-D≤δ*D at h
  rw [off_fresh_short_actual_backward_row_card G T hw e,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [h]

end
end JSP960.TrueFourCycle
