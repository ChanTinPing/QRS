module

public import TrueFourCycleNativeInitialSeamCertificate
public import TrueFourCycleNativeLateOldNamedChartDecode
public import TrueFourCycleNativeLateLongNamedBudget
@[expose] public section

/-! Fresh surviving cone positions are taken from the intersection
of the actual route seam and the old-record complement. The
fixed banks use the two literal hybrid selectors, so all their
positive row events hold on the same tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 6400000 in
theorem actual_long_fresh_named_bank_restricts_the_paid_seam
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (pivot : EffectiveScopedBase g os B ban)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x pivot)
    (hF : ∀ b,(physicalCall (leg b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)})
    (q : ℕ) (hDepth : ∀ b,(leg b).depth≤q+1) (hCap : q≤B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPin : ∀ e a,pivot=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (old untouched : Finset (Fin L)) (hDis : Disjoint old untouched)
    (hMissing : (Finset.univ\(old∪untouched)).card≤112) :
    let live := named_cone_host_ports_live hinit v vs hv τ hτ
    ∃ (fresh : Finset (Fin L)) (dir : fresh→Bool),
      let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dir z.1) z.1.val
        (live (dir z.1) z.1.val) z.2
      let mark (j : fresh) := x (.inl (τ j.val),(leg (dir j)).sx (.inl (τ j.val)))
      fresh⊆untouched ∧ Disjoint old fresh ∧ L≤old.card+fresh.card+114 ∧
      Function.Injective tag ∧
      (∀ j : fresh,(.inl (τ j.val) : EffectiveScopedBase g os B ban)≠pivot) ∧
      (∀ j b,privateRowPass (retainedSideCatalog {ter (tag (j,b))} (rootCall (L:=B) (tag (j,b)) {tag (j,b)}))
        q (mark j)
        (fun r=>x (taggedAttachmentScopeEmbedding ban
          (r,(leg (dir j)).sx (.inr (r.1.root,unitAddressOfTagged r)))))) ∧
      ∀ i j,dir i=dir j → mark i < mark j → routedNamedRank (dir i) j.val < routedNamedRank (dir i) i.val := by
  classical
  intro live
  obtain ⟨keep,chooseDir,a,tag₀,hKeep,hPath,hTag₀,hFocus⟩ :=
    actual_initial_endpoint_seam_certificate hinit ban v vs hv τ hτ hBan x pivot leg hF
  let S := untouched∩keep
  let jKeep (j : S) : keep := ⟨j.val,(Finset.mem_inter.mp j.property).2⟩
  let dir (j : S) := chooseDir (jKeep j)
  let A (j : S) := a (jKeep j)
  let tag (z : S×Bool) := canonicalConePaidTag v vs (dir z.1) z.1.val (live (dir z.1) z.1.val) z.2
  have hPath' (j : S) := hPath (jKeep j)
  have hApart (i j : S) (hij : i≠j) :
      Disjoint (coneIncomingCharge v vs (dir i) i.val) (coneIncomingCharge v vs (dir j) j.val) := by
    rw [←hFocus (jKeep i),←hFocus (jKeep j)]
    apply Finset.disjoint_left.mpr
    intro e hi hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with h|h <;> rcases hj with k|k <;>
      exact hij (Subtype.ext (congrArg (fun p : keep×Bool=>p.1.val)
        (tag₀.injective (Subtype.ext (h.symm.trans k)))))
  have hNext (j : S) : (nextCall (A j)).focus={tag (j,false),tag (j,true)} := by
    have hExact : physicalFocus (nextCall (A j)).focus=coneIncomingCharge v vs (dir j) j.val := by
      rw [show (nextCall (A j)).focus=(nextCall (a (jKeep j))).focus from rfl,
        hTag₀,physicalFocus,Finset.map_insert,Finset.map_singleton]
      exact hFocus (jKeep j)
    ext e
    rw [←physicalFocus_mem_iff,hExact]
    simp only [coneIncomingCharge,Finset.mem_insert,Finset.mem_singleton]
    change e.val=(tag (j,true)).val ∨ e.val=(tag (j,false)).val ↔ e=tag (j,false) ∨ e=tag (j,true)
    exact ⟨fun h=>h.elim (fun h=>Or.inr (Subtype.ext h)) (fun h=>Or.inl (Subtype.ext h)),
      fun h=>h.elim (fun h=>Or.inr (congrArg Subtype.val h)) (fun h=>Or.inl (congrArg Subtype.val h))⟩
  obtain ⟨hDis',hMissing'⟩ := named_old_plus_usable_fresh_loses_at_most_114 old untouched keep hDis hMissing hKeep
  obtain ⟨hRows,hOrder⟩ := fixed_initial_named_original_rows_and_order hinit ban v vs hv τ hτ hBan x pivot
    leg q hDepth hCap ter hPin S dir A hPath' tag hNext
  exact ⟨S,dir,Finset.inter_subset_left,hDis',hMissing',
    canonical_cone_paid_tags_injective v vs hv (fun j : S=>j.val) dir
      (fun j=>live (dir j) j.val) hApart,fun j=>(hPath' j).2.2,hRows,hOrder⟩

end
end JSP960.TrueFourCycle

