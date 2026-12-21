module

public import TrueFourCycleIndependentOffShortCleanGraftUnique
public import TrueFourCycleIndependentOffShortAllPortCompletion
public import TrueFourCycleIndependentOffShortNativeStoppedWidth
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact joint driver of the signed summations. Keep both the marked
port and a decorated chain with real offers; the initial pivot is
indexed, not reconstructed by quotienting paths by endpoints. -/
def OffShortPortDecorated {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :=
  Σ f : CutEdge G, OffShortLocalPort × OffNativeDecoratedTrunkFibre hw e f k

def OffShortPortAtRawPivot {G : Graph} (T : Finset Offer)
    (e : CutEdge G) (k : ℕ) :=
  Σ f : CutEdge G, OffShortLocalPort × OffNativeRawTrunkFibre T e.val f.val k

/-- Exact multiplicity-preserving forward decorations of the entire
ported roster. Reversing paths for the rejection test is performed
only after this equivalence, so it does not erase physical offers. -/
def offShortPortDecoratedEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :
    OffShortPortDecorated hw e k ≃ OffShortPortAtRawPivot T e k :=
  Equiv.sigmaCongrRight (fun f=>Equiv.prodCongr (Equiv.refl OffShortLocalPort)
    (offNativeDecoratedTrunkEquiv hw e f k))

def offShortPortDecoratedRestrictedEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ)
    (keep : OffShortPortAtRawPivot T e k→Prop) :
    {x : OffShortPortDecorated hw e k // keep (offShortPortDecoratedEquiv hw e k x)} ≃
      {x : OffShortPortAtRawPivot T e k // keep x} :=
  { toFun := fun x=>⟨offShortPortDecoratedEquiv hw e k x.val,x.property⟩
    invFun := fun x=>⟨(offShortPortDecoratedEquiv hw e k).symm x.val,by simp [x.property]⟩
    left_inv := fun x=>Subtype.ext ((offShortPortDecoratedEquiv hw e k).symm_apply_apply x.val)
    right_inv := fun x=>Subtype.ext ((offShortPortDecoratedEquiv hw e k).apply_symm_apply x.val) }

/-- Substitute the weighted physical decoration before the rootwise
absolute value. The keep predicate may contain the actual local
footprint, the exact depth, and the backward-label test jointly. -/
theorem off_short_port_decorated_weight_sum {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ)
    (keep : OffShortPortAtRawPivot T e k→Prop)
    [Fintype {x : OffShortPortDecorated hw e k // keep (offShortPortDecoratedEquiv hw e k x)}]
    [Fintype {x : OffShortPortAtRawPivot T e k // keep x}]
    (F : {x : OffShortPortAtRawPivot T e k // keep x} → ℝ) :
    (∑ x : {x : OffShortPortDecorated hw e k // keep (offShortPortDecoratedEquiv hw e k x)},
      F (offShortPortDecoratedRestrictedEquiv hw e k keep x)) =
        ∑ x : {x : OffShortPortAtRawPivot T e k // keep x}, F x :=
  (offShortPortDecoratedRestrictedEquiv hw e k keep).sum_comp F

end
end JSP960.TrueFourCycle
