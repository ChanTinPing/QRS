module

-- Unverified source: remove the purely virtual close before applying sparse relative calibration.
public import TrueFourCycleAdjacentNativePortStrictTail
public import TrueFourCycleOpenWedgeUnusedEffectivePort
public import TrueFourCycleSeedDisabledCalibration
public import BookSingleSurvivalFirstMoment
public import TrueFourCyclePreplantedPathCore
public import TrueFourCycleEffectiveRelativeCoreLifeRelative
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open Finset MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

theorem open_wedge_seed_absent_from_real_suffix (all : Finset Offer) (g : Graph)
    (T : Offer) (f : Edge) (hNo : f∉g.toFinset) (hT : f∈faceEdges T) :
    seedDisabledCatalog all g T=suffixCatalog all g := by
  have hE : ¬Eligible g T := fun h=>hNo
    (List.mem_toFinset.mpr ((eligible_iff_edges.mp h) f (mem_faceEdges.mp hT)))
  unfold seedDisabledCatalog trimOffers
  apply List.filter_eq_self.mpr
  intro U hU
  have hNe : U≠T := by
    rintro rfl
    exact hE (suffixCatalog_eligible all g U (List.mem_toFinset.mpr hU))
  simp [hNe]

theorem open_wedge_strict_real_port_tail_rebase
    {g g' : Graph} {os : List Offer} {B : ℕ} (h : g.toFinset⊆g'.toFinset) (ban : Finset Offer)
    (hReal : ∀ U : OfferType (trimOffers os ban),∀ e∈U.val.edges,e∈g.toFinset)
    (e : HostEdge g) (d : ℕ) {t : ℝ} (ht : t<2) :
    offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (closureHostEdge h e)) t =
      (callMass (outsideSingleCall (os:=os) ban B e) (d+1) t).toReal := by
  unfold offLifetimeTail
  rw [native_port_strict_lifetime_tail_eq_clipped_call_mass ban _ d t ht]
  have hEq : outsideSingleCall (os:=os) ban B (closureHostEdge h e)=
      closureCall h (outsideSingleCall (os:=os) ban B e) := by
    simp [outsideSingleCall,closureCall,rootCall]
  rw [hEq,closure_callMass h hReal]

theorem open_wedge_virtual_live_port_relative
    {g : Graph} (all : Finset Offer) (T : Offer) (f : Edge)
    (hNo : f∉g.toFinset) (hT : f∈faceEdges T)
    (h : g.toFinset⊆(f::g).toFinset) (ban : Finset Offer) (B d : ℕ) (e : HostEdge g)
    {t m ε a : ℝ} (ht : t<2) (hm : 0 < m) (ha : a ≤ ε*m)
    (hFull : let os := suffixCatalog all g
      let c := outsideSingleCall (os:=os) ban B e
      |((Measure.pi (fun _ : Address Unit g (trimOffers os ban) B=>clockMeasure))
        {ω | ((callScan c (d+1) t).run ω).2=true}).toReal-m|≤61480*ε*|m|+a) :
    |offLifetimeTail (nativeEffectivePortLifeLaw (os:=seedDisabledCatalog all g T) (B:=B)
      ban d (closureHostEdge h e)) t/m-1|≤61481*ε := by
  have hOs := open_wedge_seed_absent_from_real_suffix all g T f hNo hT
  have hRel := effective_core_native_port_life_relative (os:=suffixCatalog all g) ban d e ht hm ha hFull
  have hReal : ∀ U : OfferType (trimOffers (suffixCatalog all g) ban),∀ b∈U.val.edges,b∈g.toFinset := by
    intro U b hb
    have hU := (mem_trim_iff (suffixCatalog all g) ban U.val).mp (List.mem_toFinset.mp U.property)
    exact List.mem_toFinset.mpr ((eligible_iff_edges.mp (suffixCatalog_eligible all g _ (List.mem_toFinset.mpr hU.1))) b hb)
  have hEq := open_wedge_strict_real_port_tail_rebase (B:=B) h ban hReal e d ht
  have hOrd : offLifetimeTail (nativeEffectivePortLifeLaw (os:=suffixCatalog all g) (B:=B) ban d e) t =
      (callMass (outsideSingleCall (os:=suffixCatalog all g) ban B e) (d+1) t).toReal := by
    unfold offLifetimeTail
    rw [native_port_strict_lifetime_tail_eq_clipped_call_mass ban e d t ht]
  rw [hOs,hEq,←hOrd]
  exact hRel

theorem open_wedge_virtual_closed_port_tail_one
    {g : Graph} (all : Finset Offer) (T : Offer) (f : Edge)
    (hNo : f∉g.toFinset) (hT : f∈faceEdges T) (ban : Finset Offer) (B d : ℕ)
    (e : HostEdge (f::g)) (he : e.val=f) {t : ℝ} (ht : t<2) :
    offLifetimeTail (nativeEffectivePortLifeLaw (os:=seedDisabledCatalog all g T) (B:=B) ban d e) t=1 := by
  rw [open_wedge_seed_absent_from_real_suffix all g T f hNo hT]
  have hNever (U : Offer) (hU : U∈suffixCatalog all g) : e.val∉U.edges := by
    intro heU
    apply hNo
    rw [←he]
    exact List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (suffixCatalog_eligible all g U (List.mem_toFinset.mpr hU))) _ heU)
  rw [unused_native_port_law_eq_dirac_two ban e d hNever]
  rw [offLifetimeTail,Measure.dirac_apply' _ measurableSet_Ioi]
  simp [ht]

theorem open_wedge_native_path_ports_real (g : Graph) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (hv : ∀ j,v≠xs j) (hL : 2≤L)
    (h : g.toFinset⊆(conePathClosure xs::g).toFinset)
    (sp : Fin (L+1)→HostEdge (conePathClosure xs::g))
    (ri : Fin L→HostEdge (conePathClosure xs::g))
    (hSp : ∀ j,(sp j).val=coneSpoke v xs j) (hRi : ∀ j,(ri j).val=coneRim xs j) :
    ∀ j : EffectivePathLifeKey L,∃ e : HostEdge g,nativePathPort sp ri j=closureHostEdge h e := by
  have hDrop (z : HostEdge (conePathClosure xs::g)) (hZ : z.val≠conePathClosure xs) :
      ∃ e : HostEdge g,z=closureHostEdge h e := by
    have he : z.val∈g.toFinset := by
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp z.property)).resolve_left hZ)
    exact ⟨⟨z.val,he⟩,Subtype.ext rfl⟩
  rintro (j|j)
  · change ∃ e : HostEdge g,sp j=closureHostEdge h e
    apply hDrop
    intro he
    have hMem : (sp j).val∈conePathSpokes v xs := by
      rw [hSp j]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [he] at hMem
    exact conePathClosure_not_spoke v xs hv hMem
  · change ∃ e : HostEdge g,ri j=closureHostEdge h e
    apply hDrop
    intro he
    have hMem : (ri j).val∈conePathRims xs := by
      rw [hRi j]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [he] at hMem
    exact conePathClosure_not_rim xs hL hMem

#print axioms open_wedge_virtual_live_port_relative
#print axioms open_wedge_virtual_closed_port_tail_one
end
end JSP960.TrueFourCycle
