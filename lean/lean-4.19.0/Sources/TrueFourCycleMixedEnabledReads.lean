module

public import TrueFourCycleMixedReduceAssays
@[expose] public section

/-! Native assay reduction only needs the physical types it actually
eagerly reads to be enabled. The preplanted core history is allowed to
have additional, never-used internal types elsewhere. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation FirstRead

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem no_repeat_between_or_within_enabled_reads {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (marks : Finset Edge) {J : Type*} {full : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen full)
    (hLevel : L.enrolled = advance P seen full)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ L.host)
    (hOffer : ∀ T ∈ os, T ∈ offers)
    (hSlot : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p)
    (A : J → AssayEvidence P L offers marks full)
    (hEnabled : ∀ j d p,Action.read d p ∈ (A j).block → enabled L.seed (P.kind p)=true)
    (hDis : ∀ j k, j ≠ k → Disjoint (A j).port.focus (A k).port.focus) :
    ∀ j k c o d p, Action.read c o ∈ (A j).block → Action.read d p ∈ (A k).block →
      P.kind o = P.kind p → j = k ∧ o = p := by
  intro j k c o d p hoc hpd hKind
  have hco := h.read_focus_known_at_end P ((A j).inFull hoc)
  have hdp := h.read_focus_known_at_end P ((A k).inFull hpd)
  obtain ⟨e,he,heT⟩ := (P.sound c o hco.1).2.2
  obtain ⟨f,hf,hfT⟩ := (P.sound d p hdp.1).2.2
  have hFull := (P.sound d p hdp.1).1
  classical
  have hw : e = f := by
    by_contra hNe
    have h1 := hco.2 e he
    have h2 := hdp.2 f hf
    have hAll := two_focus_resources_enroll_face (hKind ▸ mem_faceEdges.mpr heT)
      (mem_faceEdges.mpr hfT) hNe h1.1 h1.2 h2.1 h2.2
    have hAd : L.asEnrollment.admitted (P.kind p) := ⟨L.known_face_registered _
      (hHost _ hFull) (hLevel.symm ▸ hAll),hEnabled k d p hpd⟩
    exact hNe (native_focus_type_contact_unique P L offers hco.1 hdp.1
      ((A j).nativeRead c o hoc) ((A k).nativeRead d p hpd) hKind (fun _ => hAd)
      (hOffer _ hFull) he hf (mem_faceEdges.mpr heT) (mem_faceEdges.mpr hfT))
  subst f
  have hjk : j = k := by
    by_contra hNe
    by_cases hR : e ∈ L.asResourceForest.retain marks
    · have hj : c = (A j).root := ((A j).isRootOrOutside c o hoc).resolve_right
        (fun hh => (hh e he).2 hR)
      have hk : d = (A k).root := ((A k).isRootOrOutside d p hpd).resolve_right
        (fun hh => (hh e hf).2 hR)
      rw [hj,(A j).focusEq] at he
      rw [hk,(A k).focusEq] at hf
      exact Finset.disjoint_left.mp (hDis j k hNe) he hf
    · have hj := (A j).belongsPort c o hoc e he hR
      have hk := (A k).belongsPort d p hpd e hf hR
      exact Set.disjoint_left.mp ((A j).port.outside_footprints_disjoint (A k).port (hDis j k hNe)) hj hk
  subst k
  have hcd := (A j).withinOwner c o d p hoc hpd e he hf
  subst d
  exact ⟨rfl,hSlot c o p hco.1 hdp.1 hKind⟩


set_option maxHeartbeats 900000 in
theorem canonical_reduce_mixed_enabled_reads {Root J : Type*} {g : Graph} {os : List Offer} {B m : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (L : BirthLog m) (offers : Finset Offer) (marks : Finset Edge)
    {full : List (Action (Call Root g os B) (Address Root g os B))} {seen : Finset ℕ}
    (h : Chronology (actualPresentation Root g os B hinit) seen full)
    (hLevel : L.enrolled = advance (actualPresentation Root g os B hinit) seen full)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ L.host)
    (hOffer : ∀ T ∈ os, T ∈ offers)
    (A : J → AssayEvidence (actualPresentation Root g os B hinit) L offers marks full)
    (hEnabled : ∀ j d p, Action.read d p∈(A j).block → enabled L.seed p.2.val=true)
    (hDis : ∀ j k, j ≠ k → Disjoint (A j).port.focus (A k).port.focus)
    (hLocalNodup : ∀ j, (A j).block.Nodup)
    (prio : J → Offer → ℝ)
    (hPrio : ∀ j, Function.Injective (fun z : OfferType os => prio j z.val))
    (ban : Finset Offer) (D : ℕ) (cut : J → ℝ)
    (hOldParent : ∀ j, (physicalCall (A j).root).parent = none ∨
      ∃ T ∈ ban, (physicalCall (A j).root).parent = some T)
    (hBlock : ∀ j, (A j).block =
      (timed (fun o => prio j o.2.val) catalog nextCall D (A j).root (cut j)).1)
    (hSafe : ∀ j c o, Action.invoke c o ∈ (A j).block → o.2.val ∉ ban)
    (hPass : ∀ j, (timed (fun o => prio j o.2.val) catalog nextCall D (A j).root (cut j)).2 = true) :
    certifiedFiber (Addr := fun _ : J => Address Unit g (trimOffers os ban) B)
      (fun j (_ : Unit) => (reducedAssay ban D (cut j) (A j).root).run (fun o => prio j o.2.val))
      (fun p => p.2.2.val) () ∧
    (∀ j a,a∈((reducedAssay ban D (cut j) (A j).root).run (fun o=>prio j o.2.val)).1 →
      enabled L.seed a.2.val=true) := by
  classical
  let P₀ := actualPresentation Root g os B hinit
  let old (j : J) : List Offer := (((reads (A j).block).filter (fun o => decide (o.2.val ∉ ban))).map
    (fun o => o.2.val))
  let new (j : J) : List Offer := (((reducedAssay ban D (cut j) (A j).root).run
    (fun o => prio j o.2.val)).1).map (fun o => o.2.val)
  have hTrans (j : J) : (new j).Perm (old j) ∧
      ((reducedAssay ban D (cut j) (A j).root).run (fun o => prio j o.2.val)).2 = true := by
    let c := (A j).root
    let d := reducedRoot ban c
    have hMatch := fresh_root_matches_banned_parent ban c d
      (reducedRoot_focus ban c).symm (hOldParent j) (reducedRoot_parent ban c)
    have hh := retained_assay_trim_reset hinit ban (fun z => prio j z.val) (hPrio j) D (cut j) c d hMatch
      (fun a o ho => hSafe j a o ((hBlock j).symm ▸ ho))
    obtain ⟨hp,hb⟩ := hh
    have hExact := timed_reads (fun o : Address Unit g (trimOffers os ban) B => prio j o.2.val)
      catalog nextCall D d (cut j)
    have hPerm := hp.map (Subtype.val : OfferType os → Offer)
    simp only [List.map_map,Function.comp_def] at hPerm
    change ((reads (timed (fun o : Address Unit g (trimOffers os ban) B => prio j o.2.val)
      catalog nextCall D d (cut j)).1).map (fun o => o.2.val)).Perm
      ((((reads (timed (fun o : Address Root g os B => prio j o.2.val)
        catalog nextCall D c (cut j)).1).filter (fun o => decide (o.2.val ∉ ban)))).map
        (fun o => o.2.val)) at hPerm
    have hR : (reads (timed (fun o : Address Unit g (trimOffers os ban) B => prio j o.2.val)
        catalog nextCall D d (cut j)).1) =
      ((reducedAssay ban D (cut j) c).run (fun o => prio j o.2.val)).1 := congrArg Prod.fst hExact
    rw [hR,← hBlock j] at hPerm
    exact ⟨hPerm,(congrArg Prod.snd hExact).symm.trans (hb.trans (hPass j))⟩
  have hOwner := no_repeat_between_or_within_enabled_reads P₀ L offers marks h hLevel hHost hOffer
    (canonical_catalog_type_injective hinit) A hEnabled hDis
  have hOne (j : J) :
      ((reads (A j).block).map (fun o => o.2.val)).Nodup := by
    apply physically_unique_reads _ (hLocalNodup j)
    intro c o d p hc hd he
    obtain ⟨_,rfl⟩ := hOwner j j c o d p hc hd he
    have hc' := h.read_focus_known_at_end P₀ ((A j).inFull hc)
    have hd' := h.read_focus_known_at_end P₀ ((A j).inFull hd)
    exact ⟨((catalog_mem.mp hc'.1).1.symm.trans (catalog_mem.mp hd'.1).1),rfl⟩
  have hOld (j : J) : (old j).Nodup :=
    ((List.filter_sublist).map (fun o : Address Root g os B => o.2.val)).nodup (hOne j)
  have hOldDis (j k : J) (hne : j ≠ k) : (old j).Disjoint (old k) := by
    apply List.disjoint_left.mpr
    intro f hf hg
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hf
    obtain ⟨p,hp,hg⟩ := List.mem_map.mp hg
    obtain ⟨c,hc⟩ := mem_reads_iff.mp (List.mem_of_mem_filter ho)
    obtain ⟨d,hd⟩ := mem_reads_iff.mp (List.mem_of_mem_filter hp)
    exact hne (hOwner j k c o d p hc hd (he.trans hg.symm)).1
  refine ⟨⟨fun j => (hTrans j).2,fun j => (hTrans j).1.nodup_iff.mpr (hOld j),?_⟩,?_⟩
  · intro j k hne
    apply List.disjoint_left.mpr
    intro f hf hg
    exact List.disjoint_left.mp (hOldDis j k hne) ((hTrans j).1.mem_iff.mp hf)
      ((hTrans k).1.mem_iff.mp hg)
  · intro j a ha
    have hV : a.2.val∈new j := List.mem_map_of_mem ha
    obtain ⟨o,ho,hval⟩ := List.mem_map.mp ((hTrans j).1.mem_iff.mp hV)
    obtain ⟨c,hc⟩ := mem_reads_iff.mp (List.mem_of_mem_filter ho)
    exact hval ▸ hEnabled j c o hc


end JSP960.BookJointSurvival.Timeline

