module

public import TrueFourCycleNormalizedDrift
public import TrueFourCycleTripleTelescope
@[expose] public section

/-! The connected forcing in the exact marginal ODE is precisely the
genuine three-root signed telescope, independently of the orientation
of the root incidence. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem physicalOmittedTriple_orientation_free (S : Finset Offer) (g : Graph)
    (hw : ∀ a ∈ S, Eligible g a) (e : CutEdge g) (a : CutFace S) (t : ℝ)
    (he : a ∈ (physicalCatalog g S hw).offers e) :
    physicalOmittedTriple S g hw e a t =
      rawResourceMarginal (S.erase a.val) g (a.val.a,a.val.b) t *
      rawResourceMarginal (S.erase a.val) g (a.val.b,a.val.c) t *
      rawResourceMarginal (S.erase a.val) g (a.val.a,a.val.c) t := by
  classical
  let C := physicalCatalog g S hw
  let F := physicalFace g S hw a
  let L (f : Edge) := rawResourceMarginal (S.erase a.val) g f t
  have hm : e ∈ F := (mem_physicalFace g S hw a e).mpr ((mem_physicalCatalog g S hw a e).mp he)
  have hcut := cutCatalog_children S.attach (physicalFace g S hw) (physicalFace_card g S hw) e a hm
  have hprod : physicalOmittedTriple S g hw e a t = ∏ f ∈ F, L f.val := by
    rw [← Finset.mul_prod_erase _ _ hm]
    change L e.val * (L (C.left e a).val * L (C.right e a).val) =
      L e.val * ∏ f ∈ F.erase e, L f.val
    change F.erase e = {C.left e a,C.right e a} ∧ C.left e a ≠ C.right e a at hcut
    rw [hcut.1,Finset.prod_pair hcut.2]
  rw [hprod]
  have hF : (∏ f ∈ F, L f.val) = ∏ z ∈ faceEdges a.val, L z := by
    unfold F physicalFace
    rw [Finset.prod_map]
    exact Finset.prod_attach _ _
  rw [hF]
  have h₁ : (a.val.a,a.val.b) ≠ (a.val.b,a.val.c) := fun h =>
    (Nat.ne_of_lt a.val.ab) (congrArg Prod.fst h)
  have h₂ : (a.val.a,a.val.b) ≠ (a.val.a,a.val.c) := fun h =>
    (Nat.ne_of_lt a.val.bc) (congrArg Prod.snd h)
  have h₃ : (a.val.b,a.val.c) ≠ (a.val.a,a.val.c) := fun h =>
    (Nat.ne_of_gt a.val.ab) (congrArg Prod.fst h)
  unfold faceEdges Offer.edges
  simp [h₁,h₂,h₃,mul_assoc,L]

theorem physicalTripleConnected_eq_actual_telescope (S : Finset Offer) (g : Graph)
    (hw : ∀ a ∈ S, Eligible g a) (e : CutEdge g) (a : CutFace S) (t : ℝ)
    (he : a ∈ (physicalCatalog g S hw).offers e)
    {d : ℕ} (label : Fin d ≃ ↥(S.erase a.val)) :
    physicalTripleConnected S g hw e a t =
      rootTripleConnected BookPrivateCavity.clockMeasure
        (physicalRootFunction label g (a.val.a,a.val.b) t)
        (physicalRootFunction label g (a.val.b,a.val.c) t)
        (physicalRootFunction label g (a.val.a,a.val.c) t) := by
  unfold physicalTripleConnected
  rw [physicalOmittedTriple_orientation_free S g hw e a t he]
  exact physicalConnected_forcing_eq_threeRoots label g t

end
end JSP960.TrueFourCycle

