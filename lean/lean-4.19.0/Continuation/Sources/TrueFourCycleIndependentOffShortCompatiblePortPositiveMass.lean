module

public import TrueFourCycleIndependentOffShortTrueWeightedPivotCap
public import TrueFourCycleIndependentOffShortActualWeightedPorts
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def OffShortAllPhysicalPorts {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :=
  Σ f : CutEdge G, OffShortLocalPort ×
    {D : List (OffNativeTrunkStep G T) // D.length=k ∧ offNativeTrunkChain hw e D f}

def offShortDropParentTest {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :
    OffShortPortDecorated hw e k ↪ OffShortAllPhysicalPorts hw e k where
  toFun := fun x=>⟨x.1,x.2.1,⟨x.2.2.val,x.2.2.property.1,x.2.2.property.2.1⟩⟩
  inj' := by
    rintro ⟨f,p,D⟩ ⟨g,q,E⟩ h
    have hfg : f=g := congrArg Sigma.fst h
    subst g
    have hPQ := eq_of_heq (Sigma.mk.inj h).2
    have hp : p=q := congrArg Prod.fst hPQ
    have hDE : D.val=E.val := congrArg (fun x=>x.2.val) hPQ
    subst q
    have hs : D=E := Subtype.ext hDE
    subst E
    rfl

/-- Forget the restrictive test in the positive mass only. A
dependent pivot and every physical face remain encoded. -/
theorem off_short_compatible_roster_positive_mass
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) (k : ℕ) (A : Finset (OffShortPortDecorated hw e k))
    [Fintype (OffShortAllPhysicalPorts hw e k)]
    (w : OffShortAllPhysicalPorts hw e k→ℝ) (hW : ∀ x,0≤w x) :
    (∑ x∈A,w (offShortDropParentTest hw e k x))≤∑ x,w x := by
  rw [←Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _=>hW x

end
end JSP960.TrueFourCycle