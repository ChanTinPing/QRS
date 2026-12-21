module

public import TrueFourCycleEffectiveSignedResourceProxyPathUnifiedOperatorField
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterAtLength
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Filter Set Finset
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
noncomputable section

/-- The normalized signed field starts at exactly the bare link.
This follows from the zero-time private read, not a small-error
operator comparison. -/
theorem effective_proxy_private_link_at_zero
    {T : Type} [DecidableEq T] {g : Graph} (Γ : Catalog (E:=CutEdge g) (T:=T))
    (K : C(ClockWindow,(CutEdge g×T)→ℝ)) {D : ℝ} (hD : 0<D)
    (h : EffectiveProxyPrivateData Γ (extendMap K) D)
    (u : GraphVertex g) :
    let θ := effectiveProxyPrivateClampedRatio Γ K D
    effectiveWeightedLink (effectivePhysicalLink g u D) (effectivePhysicalArrivalRatio g u θ 0)
      (effectivePhysicalRimRatio g u θ 0)=effectivePhysicalLink g u D := by
  intro θ
  have h0 : (0:ℝ)∈Icc 0 (degreeGateNormHorizon D) :=
    ⟨le_rfl,(degree_gate_normal_horizon_pos D hD).le⟩
  have hTime : effectiveLinkPhysicalTime D 0=0 := by unfold effectiveLinkPhysicalTime;simp
  have hθ (e : CutEdge g) : θ e 0=1 := by
    unfold θ effectiveProxyPrivateClampedRatio
    rw [degree_gate_windowClamp_eq h0]
    dsimp only
    rw [hTime,Real.exp_zero,one_mul]
    exact congrFun (effective_proxy_private_root_zero Γ (extendMap K) h.paired) e
  funext x y
  unfold effectiveWeightedLink effectivePhysicalArrivalRatio effectivePhysicalRimRatio
  dsimp only
  split <;> simp [hθ]

/-- Bare-link flat block at the true accepted prefix, on the
same K selected by the relative survival theorem. -/
theorem effective_proxy_bare_link_flat_of_field
    {N J s : ℕ} {T : Type} [DecidableEq T] {g : Graph}
    (Γ : Catalog (E:=CutEdge g) (T:=T)) (K : C(ClockWindow,(CutEdge g×T)→ℝ))
    {D : ℝ} (hD : 0<D) (hPriv : EffectiveProxyPrivateData Γ (extendMap K) D)
    (hOp : EffectiveProxyPhysicalOperatorPackage g D N J s
      (effectiveProxyPrivateClampedRatio Γ K D)) (u : GraphVertex g) :
    ∀ x y,|((effectivePhysicalLink g u D)^s) x y|≤
      (1+(s:ℝ)*10^s)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹ := by
  let θ := effectiveProxyPrivateClampedRatio Γ K D
  let W t := effectiveWeightedLink (effectivePhysicalLink g u D) (effectivePhysicalArrivalRatio g u θ t)
    (effectivePhysicalRimRatio g u θ t)
  have h0 : W 0=effectivePhysicalLink g u D := effective_proxy_private_link_at_zero Γ K hD hPriv u
  intro x y
  have H := (hOp u).2.1 (List.replicate s 0) x y (by simp)
  change |((List.replicate s (0:ℝ)).map W).prod x y|≤_ at H
  simpa only [List.map_replicate,List.prod_replicate,h0] using H

/-- Normalized bare row and column degree at the original cutoff.
Using a floor removes the O(D^-1) rounding penalty on each row. -/
theorem effective_proxy_bare_native_row_near_unit
    {N : ℕ} {a : ℝ} {g : Graph} {all : Finset Offer}
    (hg : NativeTerminalEndpoint N a all g)
    (hD : 0<lowerCommonD N)
    (u : GraphVertex g) :
    let p := 1+(N:ℝ)^(-a)
    let A := effectivePhysicalLink g u (lowerCommonD N)
    (∀ i,rowAbs A i≤p)∧∀ j,columnAbs A j≤p := by
  classical
  intro p A
  let D := lowerCommonD N
  let T := liveProposals all g
  have hPool : ∀ t,Eligible g t→t∈T := fun t ht=>mem_filter.mpr ⟨hg.covers t ht,ht⟩
  have hw : ∀ t∈T,Eligible g t := fun _ ht=>(mem_filter.mp ht).2
  have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hg.canonical e (List.mem_toFinset.mp he)
  have hp : 0≤p := by unfold p;positivity
  let Δ := ⌊p*D⌋₊
  have hΔ : ∀ e∈g.toFinset,(edgeHitChoices T e).card≤Δ := by
    intro e he
    apply (Nat.le_floor_iff (by positivity)).mpr
    have H := (abs_le.mp (hg.live e he)).2
    unfold p
    linarith only [H]
  have hR := effective_physical_link_rows g T hw hPool hSort hg.bounded hΔ D hD.le u
  have hb : (Δ:ℝ)*D⁻¹≤p := by
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0≤p*D by positivity))
      (inv_nonneg.mpr hD.le)).trans_eq ?_
    exact mul_inv_cancel_right₀ (show D ≠ 0 from hD.ne') p
  have hA (i j) : 0≤A i j := by unfold A effectivePhysicalLink;split <;> positivity
  refine ⟨fun i=>?_,fun j=>?_⟩
  · unfold rowAbs
    simp only [abs_of_nonneg (hA _ _)]
    exact (hR.1 i).trans hb
  · unfold columnAbs
    simp only [abs_of_nonneg (hA _ _)]
    exact (hR.2 j).trans hb

#print axioms effective_proxy_bare_link_flat_of_field
#print axioms effective_proxy_bare_native_row_near_unit
end
end JSP960.TrueFourCycle
