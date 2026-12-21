module

public import TrueFourCycleNativeCoreResourceLifetime
public import TrueFourCycleNativeCoreChronology
public import TrueFourCycleNativeEffectiveReadout
@[expose] public section

/-! Complete pathwise genuine clean-core comparison. Both the
physical roster/parent geometry and the stable singleton lifetimes
are derived, not supplied as an effective-response oracle. In
particular the same theorem applies to a tetrahedron with one
disabled face and to an oriented path. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

private theorem actual_core_port_meets_only_one (ban : Finset Offer)
    (c : Call Root g os B) (hc : ActualCorePort ban c)
    (o : Address Root g os B) (ho : o∈catalog c) :
    (faceEdges o.2.val∩(physicalCall c).focus).card=1 := by
  classical
  have hCat := (catalog_mem.mp ho).2
  obtain ⟨e,he,hE⟩ := hCat.2
  have hlo : 0<(faceEdges o.2.val∩(physicalCall c).focus).card :=
    Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨mem_faceEdges.mpr hE,he⟩⟩
  have hHi : (faceEdges o.2.val∩(physicalCall c).focus).card≤1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rcases hc with ⟨v,hv,_⟩|⟨v,w,T,hvw,hvT,hwT,hT,hF,hPar⟩
    · have has := Finset.mem_singleton.mp (hv ▸ (Finset.mem_inter.mp ha).2)
      have hbs := Finset.mem_singleton.mp (hv ▸ (Finset.mem_inter.mp hb).2)
      exact has.trans hbs.symm
    · by_contra hn
      have ha' : a=v.val ∨ a=w.val := by
        simpa only [hF,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_inter.mp ha).2
      have hb' : b=v.val ∨ b=w.val := by
        simpa only [hF,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_inter.mp hb).2
      have hBoth : v.val∈faceEdges o.2.val ∧ w.val∈faceEdges o.2.val := by
        rcases ha' with hav|haw <;> rcases hb' with hbv|hbw
        · exact (hn (hav.trans hbv.symm)).elim
        · exact ⟨hav ▸ (Finset.mem_inter.mp ha).1,hbw ▸ (Finset.mem_inter.mp hb).1⟩
        · exact ⟨hbv ▸ (Finset.mem_inter.mp hb).1,haw ▸ (Finset.mem_inter.mp ha).1⟩
        · exact (hn (haw.trans hbw.symm)).elim
      have heq := cone_two_edges_force_one_type hvw hBoth.1 hBoth.2 hvT hwT
      exact hCat.1 (show some o.2.val=(physicalCall c).parent from hPar ▸ congrArg some heq)
  omega

theorem actual_core_port_closed_by_named_child
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (c : Call Root g os B) (hc : ActualCorePort ban c)
    (o : Address Root g os B) (ho : o∈catalog c) (hO : o.2.val∈ban) :
    ActualCorePort ban (nextCall o) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hFocus : (physicalCall (nextCall o)).focus = faceEdges o.2.val\(physicalCall c).focus :=
    P.childFocus c o ho
  have hCard := Finset.card_sdiff_add_card_inter (faceEdges o.2.val) (physicalCall c).focus
  rw [←hFocus,actual_core_port_meets_only_one ban c hc o ho,faceEdges_card] at hCard
  obtain ⟨e,f,hef,hEF⟩ := Finset.card_eq_two.mp
    (show (physicalCall (nextCall o)).focus.card=2 by omega)
  have he : e∈(physicalCall (nextCall o)).focus := by simp [hEF]
  have hf : f∈(physicalCall (nextCall o)).focus := by simp [hEF]
  let es : HostEdge g := ⟨e,List.mem_toFinset.mpr (P.focusInHost (nextCall o) e he)⟩
  let fs : HostEdge g := ⟨f,List.mem_toFinset.mpr (P.focusInHost (nextCall o) f hf)⟩
  exact Or.inr ⟨es,fs,o.2.val,hef,(Finset.mem_sdiff.mp (hFocus ▸ he)).1,
    (Finset.mem_sdiff.mp (hFocus ▸ hf)).1,hO,hEF,P.childParent c o ho⟩

theorem actual_core_port_focus_in_seed
    (seed : Finset Edge) (ban : Finset Offer) (hBan : ∀ T∈ban,faceEdges T⊆seed)
    (c : Call Root g os B) (hc : ActualCorePort ban c)
    (hS : ∀ e, (physicalCall c).focus={e} → e∈seed) :
    (physicalCall c).focus⊆seed := by
  rcases hc with ⟨e,he,_⟩|⟨e,f,T,_,he,hf,hT,hF,_⟩
  · rw [he]
    exact Finset.singleton_subset_iff.mpr (hS _ he)
  · rw [hF]
    exact Finset.insert_subset_iff.mpr ⟨hBan T hT he,Finset.singleton_subset_iff.mpr (hBan T hT hf)⟩

set_option maxHeartbeats 2000000 in
theorem actual_clean_core_chronological_with_literal_deaths
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (order : List (OfferType os)) (hOrder : order.Pairwise (fun a b=>p a<p b))
    (hRoster : ∀ a,a∈order ↔ a.val∈ban)
    (d : ℕ) (u : ℝ) (hUpper : ∀ a,p a<u)
    (hShallow : ∀ e : HostEdge g,
      ¬RawReach (fun a : Address Unit g (trimOffers os ban) B'=>p (thinType ban a.2))
        catalog nextCall (d+1) (outsideSingleCall ban B' e) u)
    (k : ℕ) (t : ℝ) (c : Call Root g os B)
    (hPort : ActualCorePort ban c) (hCore : (physicalCall c).focus⊆seed)
    (hPar : ∀ a : OfferType os,(physicalCall c).parent=some a.val → t≤p a)
    (ht : t<u) (hTie : ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠t)
    (hFuel : (d+1)+1+(effectiveScheduledBefore p t order).length≤k)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall k c t).1⊆full) :
    (timed (fun a=>p a.2) catalog nextCall k c t).2=true ↔
      effectiveFocusAlive (fun a=>faceEdges a.val) p (actualOutsideResourceDeath (g:=g) p ban B' d u)
        seed order (physicalCall c).focus t := by
  have he := actual_clean_finite_core_replay (B':=B') hinit seen seed full roots hCh hCa hCanon hAll hR hZero
    p hp ban hBan hBanInternal k t c hBlock
  rw [he]
  let route : Set (Call Root g os B) := {x | ActualCorePort ban x ∧ (physicalCall x).focus⊆seed}
  let good (s : ℝ) := s<u ∧ ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠s
  exact actual_finite_core_replay_chronological (B':=B') hinit p ban order hOrder hRoster
    seed (actualOutsideResourceDeath (g:=g) p ban B' d u) route good (fun _ hx=>hx.2)
    (fun x hx o ho hb=>⟨actual_core_port_closed_by_named_child hinit ban x hx.1 o ho hb,by
      have hf := (actualPresentation Root g os B hinit).childFocus x o ho
      change (physicalCall (nextCall o)).focus=faceEdges o.2.val\(physicalCall x).focus at hf
      rw [hf]
      exact Finset.sdiff_subset.trans (hBanInternal _ hb)⟩)
    (fun a ha=>⟨hUpper a,banned_gate_is_trimmed_good_time p hp ban a ((hRoster a).mp ha)⟩)
    (d+1) (fun j hj x hx s hs=>stable_actual_trimmed_port_resource_deaths hinit p hp ban d u
      hShallow j hj x hx.1 s hs.1 hs.2)
    k c t ⟨hPort,hCore⟩ ⟨ht,hTie⟩ hPar hFuel

end
end JSP960.TrueFourCycle

