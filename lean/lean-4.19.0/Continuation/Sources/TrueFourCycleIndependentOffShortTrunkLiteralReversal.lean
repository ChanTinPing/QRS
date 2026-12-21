module

public import TrueFourCycleIndependentOffShortActualSignedJoin
public import TrueFourCycleFreshShortBackwardsParentReentry
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

structure OffNativeTrunkStep (G : Graph) (T : Finset Offer) where
  start : CutEdge G
  face : CutFace T
  finish : CutEdge G

def OffNativeTrunkStep.flip {G : Graph} {T : Finset Offer}
    (a : OffNativeTrunkStep G T) : OffNativeTrunkStep G T :=
  ⟨a.finish,a.face,a.start⟩

def offNativeTrunkChain {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) :
    CutEdge G → List (OffNativeTrunkStep G T) → CutEdge G → Prop
  | x,[],y=>x=y
  | x,a::L,y=>a.start=x ∧ a.start∈physicalFace G T hw a.face ∧
      a.finish∈physicalFace G T hw a.face ∧ a.start≠a.finish ∧
      offNativeTrunkChain hw a.finish L y

theorem off_native_trunk_chain_append {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (P Q : List (OffNativeTrunkStep G T)) :
    ∀ x y z, offNativeTrunkChain hw x P y → offNativeTrunkChain hw y Q z →
      offNativeTrunkChain hw x (P++Q) z := by
  induction P with
  | nil =>
    intro x y z hxy hyz
    change x=y at hxy
    exact hxy.symm ▸ hyz
  | cons a P ih =>
    intro x y z hxy hyz
    exact ⟨hxy.1,hxy.2.1,hxy.2.2.1,hxy.2.2.2.1,ih _ _ _ hxy.2.2.2.2 hyz⟩

/-- Exact reversal along the same actual marked host. Every triangle
type and adjacent resource occurs once. This is not distributional. -/
theorem off_native_trunk_chain_reverse {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (P : List (OffNativeTrunkStep G T)) :
    ∀ x y, offNativeTrunkChain hw x P y →
      offNativeTrunkChain hw y (P.reverse.map OffNativeTrunkStep.flip) x := by
  induction P with
  | nil =>
    intro x y h
    exact h.symm
  | cons a P ih =>
    intro x y h
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    refine off_native_trunk_chain_append hw _ _ y a.finish x
      (ih _ _ h.2.2.2.2) ?_
    exact ⟨rfl,h.2.2.1,h.2.1,Ne.symm h.2.2.2.1,h.1⟩

theorem off_native_trunk_reverse_involution {G : Graph} {T : Finset Offer}
    (P : List (OffNativeTrunkStep G T)) :
    ((P.reverse.map OffNativeTrunkStep.flip).reverse.map OffNativeTrunkStep.flip)=P := by
  rw [←List.map_reverse,List.reverse_reverse,List.map_map]
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.map_cons,ih]
    rfl

end
end JSP960.TrueFourCycle
