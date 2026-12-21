module

public import TrueFourCycleNativeCoveredFullLink
public import TrueFourCycleNativeRoutedNamedRows
@[expose] public section

/-! Each used nonpivot named factor has a genuine successful
paired continuation in one of its two actual hybrid variants.
The two promised singleton resource rows are extracted from that
same full-fuel continuation at its own named clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem routed_pivotal_named_member_has_actual_supported_caller
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (depth : ℕ) (c : Call Root g os B) (hc : supportedFocus c) (s : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (L : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target depth l r s (realRoutedEffectiveCatalogue ban (.inl c)) L) :
    ∀ a : Address Root g os B, Sum.inl a∈L→a∈catalog a.1∧supportedFocus a.1∧a.2.val∈ban := by
  induction depth generalizing c s l r L with
  | zero => exact h.elim
  | succ n ih =>
    cases L with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hh⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨b,hb,rfl,hB⟩ := hN
        intro a ha
        rcases List.mem_cons.mp ha with he|ha
        · have hEq : a=b := Sum.inl.inj he
          subst a
          have hC := (catalog_mem.mp hb).1
          exact ⟨hC.symm ▸ hb,hC.symm ▸ hc,hB⟩
        · rcases hh with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
          · simp at ha
          · exact ih (nextCall b) (eager_child_supported b.1 b.2) (r (.inl b)) r l _ hTail a ha
      | inr hP =>
        obtain ⟨e,T,hOff,_,_,_,rfl⟩ := hP
        let b := effectiveEntryAddress (B:=B) ban e T hOff
        intro a ha
        rcases List.mem_cons.mp ha with hContr|ha
        · cases hContr
        · rcases hh with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
          · simp at ha
          · obtain ⟨u,hX⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e n (nextCall b)
              (r (.inr (e,b))) r l target rest hTail (.inl a) ha
            cases hX

set_option maxHeartbeats 4200000 in
theorem real_routed_named_path_mark_pays_two_original_singleton_rows
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (depth k : ℕ) (hDep : depth≤k+1) (c : Call Root g os B) (hc : supportedFocus c)
    (s : ℝ) (X Y : EffectiveScopedBase g os B ban→ℝ)
    (pivot : EffectiveScopedBase g os B ban)
    (L : List (RealRoutedEffectiveAddress Root g os ban B))
    (row : HostEdge g→List (Address Unit g (trimOffers os ban) B))
    (hRow : ∀ e,row e⊆catalog (rootCall () {e})) :
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind := realRoutedEffectiveKey (Root:=Root) ban
    let l := X∘kind
    let r := Y∘kind
    ¬RawReach l cat next depth (.inl c) s→
    ¬RawReach r cat next depth (.inl c) s→
    PairedPivotPath (cat∘next) kind pivot depth l r s (cat (.inl c)) L →
    ∀ o : Address Root g os B,Sum.inl o∈L→(Sum.inl o.2 : EffectiveScopedBase g os B ban)≠pivot→
      ∃ (e f : HostEdge g) (b : Bool),
        let z := if b then X else Y
        let t := X (.inl o.2)
        e≠f ∧ (nextCall o).focus={e,f} ∧ X (.inl o.2)=Y (.inl o.2) ∧
        privateRowPass (row e) k t (fun a=>z (.inr (e,a))) ∧
        privateRowPass (row f) k t (fun a=>z (.inr (f,a))) := by
  classical
  intro cat next kind l r hL hR hP o ho hNo
  have hMember := routed_pivotal_named_member_has_actual_supported_caller hw ban depth c hc s l r pivot L hP o ho
  obtain ⟨e,f,hNe,hF,hPar,_,_⟩ :=
    actual_physical_child_pair_from_supported_row hw o.1 hMember.2.1 o hMember.1
  have hSup := eager_child_supported o.1 o.2
  have hE : e∈(nextCall o).focus := by simp [hF]
  have hF' : f∈(nextCall o).focus := by simp [hF]
  have hPar' : (nextCall o).parent=none∨∃ u,(nextCall o).parent=some u∧u.val∈ban :=
    Or.inr ⟨o.2,hPar,hMember.2.2⟩
  obtain ⟨hEq,hPass⟩ := paired_path_ordinary_mark_positive_at_common_fuel cat next kind pivot
    depth (k+1) hDep l r s (.inl c) L hL hR hP (.inl o) ho hNo
  change X (.inl o.2)=Y (.inl o.2) at hEq
  rcases hPass with hX|hY
  · exact ⟨e,f,true,hNe,hF,hEq,
      routed_named_positive_call_pays_each_private_resource_row hw ban (nextCall o) hSup hPar' X
        (X (.inl o.2)) k hX.1 e hE (row e) (hRow e),
      routed_named_positive_call_pays_each_private_resource_row hw ban (nextCall o) hSup hPar' X
        (X (.inl o.2)) k hX.1 f hF' (row f) (hRow f)⟩
  · have hY' : (timed (Y∘kind) cat next (k+1) (.inl (nextCall o)) (X (.inl o.2))).2=true := by
      rw [hEq]
      exact hY.2
    exact ⟨e,f,false,hNe,hF,hEq,
      routed_named_positive_call_pays_each_private_resource_row hw ban (nextCall o) hSup hPar' Y
        (X (.inl o.2)) k hY' e hE (row e) (hRow e),
      routed_named_positive_call_pays_each_private_resource_row hw ban (nextCall o) hSup hPar' Y
        (X (.inl o.2)) k hY' f hF' (row f) (hRow f)⟩

end
end JSP960.TrueFourCycle

