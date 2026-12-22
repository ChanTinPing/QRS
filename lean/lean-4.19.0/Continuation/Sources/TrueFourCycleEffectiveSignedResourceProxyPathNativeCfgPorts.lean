module

public import TrueFourCycleNativeConeCfgCompare
public import TrueFourCycleEffectiveSignedResourceProxyPathCommonArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical
noncomputable section

set_option maxHeartbeats 4200000 in
/-- The common matrix field is evaluated on the literal spoke/rim
physical keys of the selected native cone. The final closing tail
uses the actual third seed edge; it is distinct from the last
ordinary rim factor. -/
theorem effective_proxy_native_cfg_port_chart
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
    {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (u : GraphVertex g) (hu : u.val=v)
    (p : Fin (L+1)↪effectivePhysicalSpoke g u)
    (hp : ∀ j,offEndpoint u.val (p j).1.1=xs j)
    (P : CutEdge g→ℝ→ℝ) :
    (∀ j t,P (y.spoke j) t=P (p j).val t) ∧
    (∀ j : Fin L,∀ t,P (y.rim j) t=
      effectiveProxyRimField g u P (p j.castSucc) (p j.succ) t) ∧
    (0<L → ∀ t,P y.e₂ t=
      effectiveProxyRimField g u P (p (Fin.last L)) (p 0) t) := by
  constructor
  · intro j t
    congr 1
    apply Subtype.ext
    change coneSpoke v xs j=(p j).1.1
    rw [coneSpoke,←hu,←hp]
    exact (star_edge_offEndpoint u.val (p j).1.1
      (y.canonical _ (p j).1.2) (p j).2).1
  constructor
  · intro j t
    have hNe : xs j.castSucc≠xs j.succ := by
      intro hEq
      have H := congrArg Fin.val (xs.injective hEq)
      change j.val = j.val + 1 at H
      omega
    have hMem : edge (xs j.castSucc) (xs j.succ)∈g.toFinset := (y.rim j).property
    unfold effectiveProxyRimField
    simp only [hp,dite_eq_left (And.intro hNe hMem)]
    congr 1
  · intro hL t
    have hNe : xs (Fin.last L)≠xs 0 := by
      intro hEq
      have H := congrArg Fin.val (xs.injective hEq)
      change L=0 at H
      omega
    have hMem : edge (xs (Fin.last L)) (xs 0)∈g.toFinset := by
      rw [edge_comm,←show conePathClosure xs=edge (xs 0) (xs (Fin.last L)) from rfl,
        ←y.h2]
      exact y.e₂.property
    unfold effectiveProxyRimField
    simp only [hp,dite_eq_left (And.intro hNe hMem)]
    congr 1
    apply Subtype.ext
    rw [y.h2,conePathClosure,edge_comm]

#print axioms effective_proxy_native_cfg_port_chart
end
end JSP960.TrueFourCycle
