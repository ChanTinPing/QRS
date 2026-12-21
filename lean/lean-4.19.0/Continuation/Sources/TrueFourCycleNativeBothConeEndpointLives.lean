module

public import TrueFourCycleNativeLeftConeEndpointLife
public import TrueFourCycleNativeConeReverseLabels
@[expose] public section

/-! Reversing the rim changes no physical bank or clock. The remaining
seed closure is an ordinary singleton bank, separate from every path
spoke and rim side. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 15000000 in
theorem actual_right_routed_cone_equals_separated_path
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs (Fin.last L)})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i)
    (d q : ℕ) (hDepth : d+1+L≤q)
    (H : Set ℝ) (hTime : ∀ s∈H,s<2) (hMark : ∀ j,get (.inl (τ j))∈H)
    (hRaw : ∀ e,
      (∃ i : Fin (L+1),e=sp i) ∨ (∃ i : Fin L,e=ri i) →
      ¬RawReach (effectivePortClock ban get e) catalog nextCall (d+1) (outsideSingleCall ban B e) 2)
    (hNoTie : ∀ e,
      (∃ i : Fin (L+1),e=sp i) ∨ (∃ i : Fin L,e=ri i) →
      ∀ t∈H, ∀ a∈catalog (outsideSingleCall ban B e),effectivePortClock ban get e a≠t) :
    let C : SeparatedEffectivePath L :=
      ⟨fun i=>effectivePortLife ban get (sp i) d,fun j=>get (.inl (τ j)),
        fun j=>effectivePortLife ban get (ri j) d⟩
    ∀ t∈H,
      (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl r) t).2=effectivePathEndpoint (C.spokeDeaths (Fin.last L)) C.rightSteps t := by
  classical
  intro C t ht
  let ys := reverseConeLabels xs
  let τ' (i : Fin L) := τ i.rev
  let sr (i : Fin (L+1)) := sp i.rev
  let rr (i : Fin L) := ri i.rev
  have hy (i : Fin (L+1)) : v≠ys i := hV i.rev
  have hτ' (j : Fin L) : faceVerts (τ' j).val={v,ys j.castSucc,ys j.succ} := by
    rw [show τ' j=τ j.rev from rfl,hτ]
    ext z
    simp [ys,Fin.rev_castSucc,Fin.rev_succ,or_comm,or_left_comm]
  have hBan' (U : Offer) (hU : U∈os) : U∈ban↔∃ j,(τ' j).val=U := by
    rw [hBan U hU]
    exact ⟨fun ⟨i,hi⟩=>⟨i.rev,by simpa [τ'] using hi⟩,fun ⟨i,hi⟩=>⟨i.rev,hi⟩⟩
  have hSR (i : Fin (L+1)) : (sr i).val=coneSpoke v ys i := hSp i.rev
  have hRR (i : Fin L) : (rr i).val=coneRim ys i := by
    simpa [rr,coneRim,ys,Fin.rev_castSucc,Fin.rev_succ,edge_comm] using hRi i.rev
  have hF' : (physicalCall r).focus={coneSpoke v ys 0} := by simpa [ys,coneSpoke] using hF
  have hPorts (e : HostEdge g)
      (h : (∃ i : Fin (L+1),e=sr i)∨(∃ i : Fin L,e=rr i)) :
      (∃ i : Fin (L+1),e=sp i)∨(∃ i : Fin L,e=ri i) := by
    rcases h with ⟨i,hi⟩|⟨i,hi⟩
    · exact .inl ⟨i.rev,hi⟩
    · exact .inr ⟨i.rev,hi⟩
  let D : SeparatedEffectivePath L := ⟨fun i=>effectivePortLife ban get (sr i) d,
    fun j=>get (.inl (τ' j)),fun j=>effectivePortLife ban get (rr j) d⟩
  have hl := actual_left_routed_cone_equals_separated_path hinit ban get v ys hy τ' hτ' hBan'
    r hF' hP hSup sr rr hSR hRR d q hDepth H hTime (fun j=>hMark j.rev)
    (fun e h=>hRaw e (hPorts e h)) (fun e h=>hNoTie e (hPorts e h)) t ht
  change _=effectivePathEndpoint (D.spokeDeaths 0) D.leftSteps t at hl
  have h0 : D.spokeDeaths 0=C.spokeDeaths (Fin.last L) := by simp [C,D,sr]
  have hS : D.leftSteps=C.rightSteps := by
    unfold SeparatedEffectivePath.leftSteps SeparatedEffectivePath.rightSteps
    apply congrArg List.ofFn
    funext j
    simp [C,D,sr,τ',rr,Fin.rev_succ]
  simpa only [h0,hS] using hl

set_option maxHeartbeats 6300000 in
theorem actual_routed_closure_is_its_own_port_life
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (e : HostEdge g) (he : e.val=conePathClosure xs)
    (r : Call Root g os B) (hF : (physicalCall r).focus={e.val})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (d q : ℕ) (hq : d+1≤q)
    (hRaw : ¬RawReach (effectivePortClock ban get e) catalog nextCall (d+1) (outsideSingleCall ban B e) 2)
    (s : ℝ) (hs : s<2)
    (hTie : ∀ a∈catalog (outsideSingleCall ban B e),effectivePortClock ban get e a≠s) :
    (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) q (.inl r) s).2=true ↔ s<effectivePortLife ban get e d := by
  classical
  have hnone : ∀ U,r.parent=some U→U.val∈ban := by
    intro U h
    rw [hP] at h
    cases h
  have hN (U : OfferType os) (hU : (r,U)∈catalog r) (hUB : U.val∈ban) : False := by
    obtain ⟨j,hj⟩ := (hBan U.val (List.mem_toFinset.mp U.property)).mp hUB
    obtain ⟨_,f,hf,hE⟩ := (catalog_mem.mp hU).2
    have hf' : f=e.val := Finset.mem_singleton.mp (hF ▸ hf)
    have hC : conePathClosure xs∈faceEdges (τ j).val := by
      rw [hj,←he,←hf']
      exact mem_faceEdges.mpr hE
    rw [coneFace_exact_edges v xs hV (τ j).val j (hτ j)] at hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with h|h|h
    · exact conePathClosure_not_spoke v xs hV (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_spoke v xs hV (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_rim xs hL (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
  have hTyped : r.focus={e} := by
    ext u
    rw [←physicalFocus_mem_iff]
    change u.val∈(physicalCall r).focus ↔ _
    rw [hF,Finset.mem_singleton,Finset.mem_singleton]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  cases q with
  | zero => omega
  | succ q =>
    have hRoute := routed_core_bit_eq_named_and_outside_children hinit ban get r hSup hnone q s
    dsimp only at hRoute
    rw [hRoute]
    have hVac : ∀ U : OfferType os,(r,U)∈catalog r→U.val∈ban→
        get (.inl U)<s →
        (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
          (realRoutedEffectiveNext ban) q (.inl (nextCall (r,U))) (get (.inl U))).2=false :=
      fun U hU hb _=>(hN U hU hb).elim
    simp only [hTyped,Finset.mem_singleton]
    rw [show (∀ u : HostEdge g,u = e → routedOutsideBit ban get (q+1) u s=true) ↔
      routedOutsideBit ban get (q+1) e s=true from
      ⟨fun h=>h e rfl,fun h u hu=>hu.symm ▸ h⟩]
    have hLife := effective_port_life_stable_on_real_private_raw_cut ban get e d (q+1) hq hRaw s hs hTie
    exact ⟨fun h=>hLife.mp h.1,fun h=>⟨hLife.mpr h,hVac⟩⟩

end
end JSP960.TrueFourCycle
