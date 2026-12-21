module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeSimpleChart
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Finset
open scoped Classical
noncomputable section

/-- Preserve the *occupied* closure when moving from an owned native cone
to the physical star walk. The last mask is not an independent rim. -/
theorem effective_proxy_native_cone_closed_walk
    {L : ℕ} {T : Offer} {g : Graph} {first : Edge}
    (u : GraphVertex g) (xs : Fin (L+1)↪ℕ)
    (h : (OwnedMarkedCore.cone u.val L xs).valid T g first) :
    ∃ y : Fin (L+1)↪effectivePhysicalSpoke g u,
      (∀ j,offEndpoint u.val (y j).1.1=xs j) ∧
      (∀ j : Fin L,∀ D : ℝ,effectivePhysicalLink g u D (y j.castSucc) (y j.succ)=D⁻¹) ∧
      ∀ D : ℝ,effectivePhysicalLink g u D (y (Fin.last L)) (y 0)=D⁻¹ := by
  obtain ⟨y,hy,hr⟩:=effective_proxy_native_cone_spokes u xs h
  refine ⟨y,hy,hr,?_⟩
  intro D
  have hL : 3≤L := h.1
  have hn : xs (Fin.last L)≠xs 0 := by
    intro H
    have H' := congrArg Fin.val (xs.injective H)
    change L=0 at H'
    omega
  have hClose : conePathClosure xs∈g.toFinset := by
    have H : conePathClosure xs∈conePathCore u.val xs := Finset.mem_insert_self _ _
    rw [←h.2.2.2.2.1] at H
    exact (Finset.mem_filter.mp H).1
  unfold effectivePhysicalLink
  rw [hy,hy,edge_comm]
  simp only [conePathClosure] at hClose
  simp [hn,hClose]

/-- An injection chart may choose any witnesses of the physical spoke
representations. Off-endpoint recovery prevents collapsing two owned
cones at fixed centre and length, even without a uniqueness premise
for the chart construction. -/
theorem effective_proxy_native_core_chart_injective
    {X : Type*} {L : ℕ} {g : Graph} (u : GraphVertex g)
    (labels : X→(Fin (L+1)↪ℕ)) (hLabels : Function.Injective labels)
    (w : X→(Fin (L+1)↪effectivePhysicalSpoke g u))
    (h : ∀ x j,offEndpoint u.val (w x j).1.1=labels x j) :
    Function.Injective w := by
  intro x y H
  apply hLabels
  apply Function.Embedding.ext
  intro j
  rw [←h x j,←h y j,H]

#print axioms effective_proxy_native_cone_closed_walk
#print axioms effective_proxy_native_core_chart_injective
end
end JSP960.TrueFourCycle
