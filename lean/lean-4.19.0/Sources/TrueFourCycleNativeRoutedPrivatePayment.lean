module

public import TrueFourCycleNativeUniquePrivateWord
@[expose] public section

/-! Actual paid positive rows at every nonpivot private gate of
either named-to-private pivotal route. At entry the original
focus is the tagged singleton root, not a guessed attachment;
beyond entry it comes from the genuine trimmed private call. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem routed_private_member_uses_its_actual_trimmed_caller
    (ban : Finset Offer) (e : HostEdge g)
    (k : ℕ) (c : Call Unit g (trimOffers os ban) B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    ∀ f (b : Address Unit g (trimOffers os ban) B), Sum.inr (f,b)∈path →
      f=e ∧ b∈catalog b.1 ∧ supportedFocus b.1 := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      intro f b hb
      rcases List.mem_cons.mp hb with hEq|hMem
      · have hE := Sum.inr.inj hEq
        have he : f=e := congrArg Prod.fst hE
        have hb' : b=a := congrArg Prod.snd hE
        subst b
        have hC := (catalog_mem.mp ha).1
        exact ⟨he,hC.symm ▸ ha,hC.symm ▸ hc⟩
      · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
        · exact (List.not_mem_nil hMem).elim
        · exact ih (nextCall a) (eager_child_supported a.1 a.2) (r (.inr (e,a))) r l rest hTail f b hMem

theorem routed_named_start_private_member_uses_its_actual_trimmed_caller
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    ∀ f (b : Address Unit g (trimOffers os ban) B), Sum.inr (f,b)∈path →
      b∈catalog b.1 ∧ supportedFocus b.1 := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,_,rfl,_⟩ := hN
        intro f b hb
        rcases List.mem_cons.mp hb with hEq|hMem
        · cases hEq
        · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
          · exact (List.not_mem_nil hMem).elim
          · exact ih (nextCall a) (eager_child_supported a.1 a.2) (r (.inl a)) r l rest hTail f b hMem
      | inr hP =>
        obtain ⟨e,T,hOff,_,_,hE,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        intro f b hb
        rcases List.mem_cons.mp hb with hEq|hMem
        · have hb' : b=a := congrArg Prod.snd (Sum.inr.inj hEq)
          subst b
          refine ⟨?_,?_⟩
          · apply catalog_mem.mpr
            refine ⟨rfl,?_⟩
            change (some T.val≠none) ∧ ∃ x∈physicalFocus ({e}:Finset (HostEdge g)),x∈T.val.edges
            exact ⟨by simp,e.val,by simp [physicalFocus],mem_faceEdges.mp hE⟩
          · change ({e} : Finset (HostEdge g)).card ≤ 1
            simp
        · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
          · exact (List.not_mem_nil hMem).elim
          · exact (routed_private_member_uses_its_actual_trimmed_caller ban e k (nextCall a)
              (eager_child_supported a.1 a.2) (r (.inr (e,a))) r l target rest hTail f b hMem).2

theorem actual_positive_private_call_pays_every_retained_subrow
    (c : Call Unit g os B) (get : Address Unit g os B→ℝ) (t : ℝ) (k : ℕ)
    (h : (timed get catalog nextCall (k+1) c t).2=true)
    (row : List (Address Unit g os B)) (hRow : row⊆catalog c) :
    privateRowPass row k t get := by
  apply (private_row_pass_iff _ _ _ _).mpr
  intro a ha ht
  change ((JSP960.BookSingleSurvival.Eager.scanner (catalog∘nextCall) k (get a) (catalog (nextCall a))).run get).2=false
  rw [←congrArg Prod.snd (timed_reads get catalog nextCall k (nextCall a) (get a))]
  exact (timed_succ_bit_iff_all_earlier_reject get catalog nextCall k c t).mp h a (hRow ha) ht

set_option maxHeartbeats 3500000 in
theorem real_routed_private_path_mark_pays_one_actual_paired_row
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (depth k : ℕ) (hDep : depth≤k+1) (c : Call Root g os B) (hc : supportedFocus c)
    (s : ℝ) (X Y : EffectiveScopedBase g os B ban→ℝ)
    (pivot : EffectiveScopedBase g os B ban)
    (L : List (RealRoutedEffectiveAddress Root g os ban B))
    (f : HostEdge g) (a : Address Unit g (trimOffers os ban) B)
    (row : List (Address Unit g (trimOffers os ban) B)) (hRow : row⊆catalog (nextCall a)) :
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind := realRoutedEffectiveKey (Root:=Root) ban
    let l := X∘kind
    let r := Y∘kind
    ¬RawReach l cat next depth (.inl c) s→
    ¬RawReach r cat next depth (.inl c) s→
    PairedPivotPath (cat∘next) kind pivot depth l r s (cat (.inl c)) L →
    Sum.inr (f,a)∈L → (.inr (f,a) : EffectiveScopedBase g os B ban)≠pivot →
      a∈catalog a.1 ∧ supportedFocus a.1 ∧ X (.inr (f,a))=Y (.inr (f,a)) ∧
      ∃ b : Bool, privateRowPass row k (X (.inr (f,a)))
        (fun q=>(if b then X else Y) (.inr (f,q))) := by
  intro cat next kind l r hL hR hP ha hNo
  have hA := routed_named_start_private_member_uses_its_actual_trimmed_caller hw ban depth c hc s l r
    pivot L hP f a ha
  obtain ⟨hEq,hPass⟩ := paired_path_ordinary_mark_positive_at_common_fuel cat next kind pivot
    depth (k+1) hDep l r s (.inl c) L hL hR hP (.inr (f,a)) ha hNo
  change X (.inr (f,a))=Y (.inr (f,a)) at hEq
  refine ⟨hA.1,hA.2,hEq,?_⟩
  rcases hPass with hX|hY
  · exact ⟨true,actual_positive_private_call_pays_every_retained_subrow (nextCall a)
      (fun q=>X (.inr (f,q))) _ k
      ((routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) ban X f _ _ _).symm ▸ hX.1)
      row hRow⟩
  · rw [hEq]
    exact ⟨false,actual_positive_private_call_pays_every_retained_subrow (nextCall a)
      (fun q=>Y (.inr (f,q))) _ k
      ((routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) ban Y f _ _ _).symm ▸ hY.2)
      row hRow⟩

end
end JSP960.TrueFourCycle

