module

public import TrueFourCycleNativeCleanOpenReversePhysical
public import TrueFourCycleNativeRoutedNamedPayPair
@[expose] public section

/-! At least one named face is genuinely invoked by a nonzero
connected brace on distinct singleton roots. Thus a tetrahedron,
where every named face contains the outside label, cannot acquire
a spurious clean coefficient before that label is really enrolled. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

theorem routed_singleton_pivot_without_any_named_visit_keeps_root_tag
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (a : HostEdge g) (tag : Root) (q : ℕ) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (hPath : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target q l r t
      (realRoutedEffectiveCatalogue ban (.inl (rootCall tag {a}))) path)
    (hNo : ∀ o : Address Root g os B,Sum.inl o∉path) :
    ∃ y,target=.inr (a,y) := by
  classical
  let c : Call Root g os B := rootCall tag {a}
  have hSup : supportedFocus c := by change ({a}:Finset (HostEdge g)).card≤1; simp
  cases q with
  | zero => exact hPath.elim
  | succ k =>
    cases path with
    | nil => exact hPath.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := hPath
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hSup o ho with
      | inl hn =>
        obtain ⟨p,_,rfl,_⟩ := hn
        exact (hNo p List.mem_cons_self).elim
      | inr hp =>
        obtain ⟨b,U,hOff,_,hb,_,rfl⟩ := hp
        have hEq : b=a := by simpa [c,rootCall] using hb
        subst b
        let p := effectiveEntryAddress (B:=B) ban a U hOff
        rcases hMore with ⟨hT,_⟩|⟨_,_,_,hR⟩
        · exact ⟨p,hT.symm⟩
        · obtain ⟨z,hz,hZ⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ k _ _ _ _ _ hR
          obtain ⟨b,hB⟩ := routed_private_pivot_path_has_only_its_initial_tag ban a k (nextCall p)
            (r (.inr (a,p))) r l target rest hR z hz
          exact ⟨b,hZ.symm.trans (congrArg (realRoutedEffectiveKey ban) hB)⟩

set_option maxHeartbeats 16500000 in
theorem nonzero_distinct_root_brace_invokes_a_named_offer_in_original
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (a : Fin 3→HostEdge g) (tag : Fin 3→Root) (hInj : Function.Injective a)
    (hR : ∀ j,r j=rootCall (tag j) {a j})
    (whole : CatalogTape Root g os B) :
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    (∀ (j : Fin 6) (U : OfferType os),
       let s := (sixSelectorMode j).pick num (num.symm i)
       U∈projectedInvokes (routedNamedInvokeKey ban)
         (timed (masterScoreSelector x s∘key) cat next q (.inl (r (sixSelectorRoot j))) (t (sixSelectorRoot j))).1 →
       ∃ c o,Action.invoke c o∈whole ∧ o.2=U) →
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ c o,Action.invoke c o∈whole ∧ o.2.val∈ban := by
  classical
  intro key cat next f hReplay hNon
  have hw : ∀ T∈os.toFinset,Eligible g T := fun U hU=>hinit U (List.mem_toFinset.mp hU)
  obtain ⟨j,hj,⟨Z₀,hZ₀⟩,⟨Z₁,hZ₁⟩⟩ :=
    actual_three_root_brace_has_two_scoped_active_routes ban x num i q r t hNon
  have hVisits : (∃ o : Address Root g os B,Sum.inl o∈Z₀.path)∨
      (∃ o : Address Root g os B,Sum.inl o∈Z₁.path) := by
    by_contra! hNo
    have rootPath (b : Fin 3) (Z : ScopedActiveRoute ban x (num.symm i) q (r b) (t b))
       (hNo : ∀ o : Address Root g os B,Sum.inl o∉Z.path) :
        ∃ y,num.symm i=.inr (a b,y) := by
      have hP := Z.route
      change PairedPivotPath (cat∘next) key (num.symm i) q _ _ (t b) (cat (.inl (r b))) Z.path at hP
      have hMove : cat (.inl (r b))=cat (.inl (rootCall (tag b) {a b})) := congrArg (fun c=>cat (Sum.inl c)) (hR b)
      exact routed_singleton_pivot_without_any_named_visit_keeps_root_tag hw ban
        (a b) (tag b) q (t b) _ _ (num.symm i) Z.path (hMove ▸ hP) hNo
    obtain ⟨c,hC⟩ := rootPath 0 Z₀ hNo.1
    obtain ⟨b,hB⟩ := rootPath j Z₁ hNo.2
    have hEq := congrArg Prod.fst (Sum.inr.inj (hB.symm.trans hC))
    exact hj (hInj hEq)
  have hNamed (b : Fin 3) (Z : ScopedActiveRoute ban x (num.symm i) q (r b) (t b))
      (o : Address Root g os B) (ho : Sum.inl o∈Z.path) : o.2.val∈ban := by
    have hs : supportedFocus (r b) := by rw [hR]; change ({a b}:Finset (HostEdge g)).card≤1; simp
    exact (routed_pivotal_named_member_has_actual_supported_caller hw ban q (r b) hs (t b)
      _ _ (num.symm i) Z.path Z.route o ho).2.2
  have lift (p : Fin 6) (o : Address Root g os B)
      (hN : o.2.val∈ban)
      (hP : o.2∈projectedInvokes (routedNamedInvokeKey ban)
        (timed (masterScoreSelector x ((sixSelectorMode p).pick num (num.symm i))∘key) cat next q
          (.inl (r (sixSelectorRoot p))) (t (sixSelectorRoot p))).1) :
      ∃ c o,Action.invoke c o∈whole ∧ o.2.val∈ban := by
    obtain ⟨c,a,ha,he⟩ := hReplay p o.2 hP
    exact ⟨c,a,ha,he.symm ▸ hN⟩
  rcases hVisits with ⟨o,ho⟩|⟨o,ho⟩
  · obtain ⟨s,hs,hO⟩ := routed_marked_path_named_gate_reaches_one_scan ban x (num.symm i) q (r 0) (t 0) Z₀ o ho
    have hS : s=scopedFullSelector num i false∨s=scopedFullSelector num i true := by
      rcases hs with eq|eq <;> rcases hZ₀ with h|h
      · exact Or.inl (eq.trans h.1)
      · exact Or.inr (eq.trans h.1)
      · exact Or.inr (eq.trans h.2)
      · exact Or.inl (eq.trans h.2)
    rcases hS with rfl|rfl
    · exact lift 0 o (hNamed 0 Z₀ o ho) (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)
    · exact lift 1 o (hNamed 0 Z₀ o ho) (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)
  · obtain ⟨s,hs,hO⟩ := routed_marked_path_named_gate_reaches_one_scan ban x (num.symm i) q (r j) (t j) Z₁ o ho
    have hS : s=scopedPrefixSelector num (i.val+1)∨s=scopedPrefixSelector num i.val := by
      rcases hs with eq|eq <;> rcases hZ₁ with h|h
      · exact Or.inl (eq.trans h.1)
      · exact Or.inr (eq.trans h.1)
      · exact Or.inr (eq.trans h.2)
      · exact Or.inl (eq.trans h.2)
    have hN := hNamed j Z₁ o ho
    fin_cases j
    · exact (hj rfl).elim
    · rcases hS with rfl|rfl
      · exact lift 2 o hN (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)
      · exact lift 3 o hN (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)
    · rcases hS with rfl|rfl
      · exact lift 4 o hN (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)
      · exact lift 5 o hN (by simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hO)

end
end JSP960.TrueFourCycle

