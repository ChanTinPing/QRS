module

public import TrueFourCycleNativeWholeRoutePins
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-! The effective side of an initial physical defect is counted
conditional on the fixed cut host. Its single retained private
suffix is a genuine catalogue word, with at most 3D choices
per gate under the true live-row bound. No spread estimate for
a second conditional host and no assumption of fresh labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def boundedCatalogueWords {C O T : Type*} [DecidableEq O] [DecidableEq T] (row : C→List O)
    (next : O→C) (key : O→T) (c : C) : ℕ→Finset (List T)
  | 0 => {[]}
  | m+1 => (row c).toFinset.biUnion (fun a=>
      (boundedCatalogueWords row next key (next a) m).image (List.cons (key a)))

theorem bounded_catalogue_words_card {C O T : Type*} [DecidableEq O] [DecidableEq T]
    (row : C→List O) (next : O→C) (key : O→T) (good : C→Prop) (w : ℕ)
    (hState : ∀ c o,o∈row c → good (next o))
    (hW : ∀ c,good c→(row c).toFinset.card≤w)
    (m : ℕ) (c : C) (hc : good c) : (boundedCatalogueWords row next key c m).card≤w^m := by
  classical
  induction m generalizing c with
  | zero => simp [boundedCatalogueWords]
  | succ m ih =>
    rw [boundedCatalogueWords,pow_succ']
    refine (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (hW _ hc))
    intro a ha
    exact Finset.card_image_le.trans (ih (next a) (hState _ _ (List.mem_toFinset.mp ha)))

theorem actual_supported_focus_card_le_three
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hc : supportedFocus c) :
    c.focus.card≤3 := by
  classical
  cases hp:c.parent with
  | none =>
    exact (show c.focus.card≤1 by simpa [supportedFocus,hp] using hc).trans (by decide)
  | some p =>
    have hF : c.focus⊆physicalFace g os.toFinset hw p := by
      have h' : ∀ e∈c.focus,e.val∈faceEdges p.val := by simpa [supportedFocus,hp] using hc
      intro e he
      exact (mem_physicalFace g os.toFinset hw p e).mpr (h' _ he)
    exact (Finset.card_le_card hF).trans (physicalFace_card g os.toFinset hw p).le

theorem actual_supported_catalogue_width
    (hw : ∀ T∈os.toFinset,Eligible g T) (D : ℕ)
    (hD : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    (c : Call Root g os B) (hc : supportedFocus c) :
    (by classical exact (catalog c).toFinset.card)≤3*D := by
  classical
  let u := c.focus.biUnion (hostPrivateOffers hw c)
  have hLoc : ∀ e : HostEdge g,(hostPrivateOffers hw c e).card≤D := by
    intro e
    cases hp:c.parent with
    | none => simpa [hostPrivateOffers,hp] using hD e
    | some p =>
      simp only [hostPrivateOffers,hp]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (hD e)
  have hU : (catalog c).toFinset⊆u.image (fun T=>(c,T)) := by
    intro a ha
    have hm := List.mem_toFinset.mp ha
    have hC := (catalog_mem.mp hm).1
    rcases a with ⟨a,T⟩
    change a=c at hC
    subst a
    obtain ⟨e,he,hT⟩ := (candidate_exact_union hw c T).mp hm
    exact Finset.mem_image.mpr ⟨T,Finset.mem_biUnion.mpr ⟨e,he,hT⟩,rfl⟩
  exact ((Finset.card_le_card hU).trans Finset.card_image_le).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _=>hLoc e)).trans
      (Nat.mul_le_mul_right D (actual_supported_focus_card_le_three hw c hc)))

theorem actual_private_catalogue_word_count
    (hw : ∀ T∈os.toFinset,Eligible g T) (D : ℕ)
    (hD : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    (m : ℕ) (c : Call Root g os B) (hc : supportedFocus c) :
    (boundedCatalogueWords catalog nextCall Prod.snd c m).card≤(3*D)^m := by
  exact bounded_catalogue_words_card catalog nextCall Prod.snd supportedFocus (3*D)
    (fun _ a _=>eager_child_supported a.1 a.2)
    (actual_supported_catalogue_width hw D hD) m c hc

theorem private_call_pivotal_word_is_actual_catalogue_word
    (ban : Finset Offer) (tag : HostEdge g)
    (k : ℕ) (c : Call Unit g (trimOffers os ban) B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (tag,c))) path) :
    let w := routedPrivateWord ban path
    w∈boundedCatalogueWords catalog nextCall Prod.snd c w.length := by
  classical
  intro w
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a tail =>
      obtain ⟨ha,_,_,_,_,_,hMore⟩ := h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      change b.2::routedPrivateWord ban tail∈boundedCatalogueWords catalog nextCall Prod.snd c
        (b.2::routedPrivateWord ban tail).length
      rw [List.length_cons,boundedCatalogueWords]
      apply Finset.mem_biUnion.mpr
      refine ⟨b,List.mem_toFinset.mpr hb,Finset.mem_image.mpr ⟨routedPrivateWord ban tail,?_,rfl⟩⟩
      rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hNext⟩
      · simp [routedPrivateWord,boundedCatalogueWords]
      · exact ih (nextCall b) (r (.inr (tag,b))) r l tail hNext

set_option maxHeartbeats 3000000 in
theorem named_start_private_word_is_actual_catalogue_word
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path)
    (hCap : k≤B) :
    let w := routedPrivateWord ban path
    w∈boundedCatalogueWords catalog nextCall Prod.snd (rootCall (L:=B) () {e}) w.length := by
  classical
  intro w
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      have hWhole := h
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,_,rfl,_⟩ := hN
        rcases hMore with ⟨hFalse,_⟩|⟨_,_,_,hTail⟩
        · cases hFalse
        · exact ih (nextCall a) (eager_child_supported a.1 a.2)
            (r (.inl a)) r l rest hTail (Nat.le_of_succ_le hCap)
      | inr hP =>
        obtain ⟨f,T,hOff,_,_,hFace,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban f T hOff
        have hA : a∈catalog (rootCall () {f}) := by
          apply catalog_mem.mpr
          refine ⟨rfl,?_⟩
          change (some T.val≠none) ∧ ∃ z∈physicalFocus ({f}:Finset (HostEdge g)),z∈T.val.edges
          exact ⟨by simp,f.val,by simp [physicalFocus],mem_faceEdges.mp hFace⟩
        have hTag : f=e := by
          have hChain := named_start_private_suffix_has_full_stem_chain hw ban (k+1) hCap c hc t l r e y _ hWhole
          exact hChain.1
        subst f
        change a.2::routedPrivateWord ban rest∈boundedCatalogueWords catalog nextCall Prod.snd (rootCall (L:=B) () {e})
          (a.2::routedPrivateWord ban rest).length
        rw [List.length_cons,boundedCatalogueWords]
        apply Finset.mem_biUnion.mpr
        refine ⟨a,List.mem_toFinset.mpr hA,Finset.mem_image.mpr ⟨routedPrivateWord ban rest,?_,rfl⟩⟩
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
        · simp [routedPrivateWord,boundedCatalogueWords]
        · exact private_call_pivotal_word_is_actual_catalogue_word ban e k (nextCall a)
            (r (.inr (e,a))) r l (.inr (e,y)) rest hTail

end
end JSP960.TrueFourCycle

