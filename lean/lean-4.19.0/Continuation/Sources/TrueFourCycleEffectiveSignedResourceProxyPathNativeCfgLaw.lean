module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCfgPorts
public import TrueFourCycleEffectiveSignedResourceProxyPathAbsentRimLaw
public import TrueFourCycleEffectiveFactorPathWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Equality of the entire reference lifetime family on the literal
named core. Every coordinate of a retained path is a true physical
port, so the auxiliary absent-rim probability never occurs here. -/
theorem effective_proxy_native_cfg_law_eq
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
    {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (u : GraphVertex g) (hu : u.val=v)
    (p : Fin (L+1)↪effectivePhysicalSpoke g u)
    (hp : ∀ j,offEndpoint u.val (p j).1.1=xs j)
    (P : CutEdge g→Measure ℝ) :
    (fun i=>P (nativePathPort y.spoke y.rim i)) =
      effectiveLabelPathLifetimes p (fun z=>P z.1) (effectiveProxyFullRimLaw g u P) := by
  funext i
  cases i with
  | inl j =>
    change P (y.spoke j)=P (p j).val
    apply congrArg P
    apply Subtype.ext
    change coneSpoke v xs j=(p j).1.1
    rw [coneSpoke,←hu,←hp j]
    exact (star_edge_offEndpoint u.val (p j).1.1
      (y.canonical _ (p j).1.2) (p j).2).1
  | inr j =>
    change P (y.rim j)=effectiveProxyFullRimLaw g u P (p j.castSucc) (p j.succ)
    have hNe : xs j.castSucc≠xs j.succ := by
      intro hEq
      have H := congrArg Fin.val (xs.injective hEq)
      change j.val = j.val + 1 at H
      omega
    have hMem : edge (xs j.castSucc) (xs j.succ)∈g.toFinset := (y.rim j).property
    simp only [effectiveProxyFullRimLaw,hp,dite_eq_left (And.intro hNe hMem)]
    rfl

#print axioms effective_proxy_native_cfg_law_eq
end
end JSP960.TrueFourCycle
