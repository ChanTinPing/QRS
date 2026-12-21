module

public import TrueFourCycleNativeStaticCatalogueRawCap
@[expose] public section

/-! One fixed effective open-link presentation has a true raw
cutoff uniform over all its master selectors. The two original
replicas merely double the physical catalogue width; no union
over functions from gates to replicas, or over unused addresses. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def routedSupportedCall (ban : Finset Offer) :
    RealRoutedEffectiveCall Root g os ban B→Prop
  | .inl c => supportedFocus c
  | .inr (_,c) => supportedFocus c

theorem actual_routed_child_remains_supported (ban : Finset Offer)
    (o : RealRoutedEffectiveAddress Root g os ban B) :
    routedSupportedCall ban (realRoutedEffectiveNext ban o) := by
  cases o with
  | inl a => exact eager_child_supported a.1 a.2
  | inr z => exact eager_child_supported z.2.1 z.2.2

theorem list_image_to_finset_card_le {A Q : Type*} [DecidableEq A] [DecidableEq Q] (l : List A) (f : A→Q) :
    (by classical exact (l.map f).toFinset.card)≤(by classical exact l.toFinset.card) := by
  classical
  have he : (l.map f).toFinset=l.toFinset.image f := by
    ext a
    simp [List.mem_map]
  rw [he]
  exact Finset.card_image_le

theorem actual_effective_routed_catalogue_width
    (ban : Finset Offer) (D : ℕ)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤D)
    (c : RealRoutedEffectiveCall Root g os ban B) (hc : routedSupportedCall ban c) :
    (by classical exact (realRoutedEffectiveCatalogue ban c).toFinset.card)≤3*D := by
  classical
  cases c with
  | inl c =>
    exact (list_image_to_finset_card_le (catalog c) (realRoutedCoreAddress ban)).trans
      (actual_supported_catalogue_width hw D hW c hc)
  | inr z =>
    exact (list_image_to_finset_card_le (catalog z.2) (fun a=>(.inr (z.1,a) :
      RealRoutedEffectiveAddress Root g os ban B))).trans (actual_supported_catalogue_width hV D hX z.2 hc)

def bothRepCatalogue {O C : Type*} (cat : C→List O) (c : C) : List (O×Bool) :=
  (cat c).flatMap (fun o=>[(o,false),(o,true)])

theorem both_rep_catalogue_width {O C : Type*}
    (cat : C→List O) (c : C) :
    (by classical exact (bothRepCatalogue cat c).toFinset.card)≤2*(by classical exact (cat c).toFinset.card) := by
  classical
  have hsub : (bothRepCatalogue cat c).toFinset⊆(cat c).toFinset×ˢ(Finset.univ : Finset Bool) := by
    rintro ⟨o,b⟩ h
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    apply Finset.mem_product.mpr
    refine ⟨List.mem_toFinset.mpr ?_,Finset.mem_univ _⟩
    rcases List.mem_cons.mp he with hEq|he
    · exact (congrArg Prod.fst hEq).symm ▸ hr
    rcases List.mem_cons.mp he with hEq|he
    · exact (congrArg Prod.fst hEq).symm ▸ hr
    · exact (List.not_mem_nil he).elim
  exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.mul_comm])

theorem raw_reach_for_any_selector_is_real_doubled_walk {C O Q : Type*}
    (cat : C→List O) (next : O→C) (key : O→Q)
    (sx : Q→Bool) (x : Q×Bool→ℝ) (c : C) (t : ℝ) (d : ℕ)
    (h : RawReach (fun a=>x (key a,sx (key a))) cat next d c t) :
    RawReach (fun a : O×Bool=>x (key a.1,a.2)) (bothRepCatalogue cat) (next∘Prod.fst) d c t := by
  induction d generalizing c t with
  | zero => trivial
  | succ d ih =>
    obtain ⟨o,ho,hT,hRec⟩ := h
    refine ⟨(o,sx (key o)),?_,hT,ih _ _ hRec⟩
    apply List.mem_flatMap.mpr
    exact ⟨o,ho,by cases sx (key o) <;> simp⟩

set_option maxHeartbeats 4500000 in
theorem actual_routed_effective_common_raw_cutoff
    (ban : Finset Offer) (D : ℕ)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤D)
    {R : ℕ} (root : Fin R→RealRoutedEffectiveCall Root g os ban B)
    (hRoot : ∀ r,routedSupportedCall ban (root r)) (t : Fin R→ℝ) (d : ℕ) :
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Bool→ℝ | ∃ r,∃ sx : EffectiveScopedBase g os B ban→Bool,
        RawReach (fun a=>x (key a,sx (key a))) cat next d (root r) (t r)}≤
      ((R*(6*D)^d : ℕ):ℝ≥0∞)*(d.factorial:ℝ≥0∞)⁻¹ := by
  classical
  intro key cat next
  have hWide (c : RealRoutedEffectiveCall Root g os ban B) (hc : routedSupportedCall ban c) :
      (@List.toFinset _ (Classical.decEq _) (bothRepCatalogue cat c)).card≤6*D := by
    have hOne : @List.toFinset _ (Classical.decEq _) (cat c)=(cat c).toFinset := by
      ext z
      simp only [List.mem_toFinset]
    have h0 := both_rep_catalogue_width cat c
    rw [hOne] at h0
    have hRight : 2*(cat c).toFinset.card≤6*D := by
      have hh := Nat.mul_le_mul_left 2 (actual_effective_routed_catalogue_width ban D hw hV hW hX c hc)
      simpa [←Nat.mul_assoc] using hh
    refine (le_of_eq ?_).trans (h0.trans hRight)
    congr 1
    ext z
    simp only [List.mem_toFinset]
  have h := actual_raw_catalogue_cutoff_mass (bothRepCatalogue cat) (next∘Prod.fst)
    (fun a=> (key a.1,a.2)) (routedSupportedCall ban) (6*D) hWide
    (fun _ _ a _=>actual_routed_child_remains_supported ban a.1) root hRoot t d
  refine (measure_mono (t:={x : ScopeKeys g os B ban Bool→ℝ | ∃ r,
    RawReach (x ∘ (fun a : RealRoutedEffectiveAddress Root g os ban B×Bool=>(key a.1,a.2)))
      (bothRepCatalogue cat) (next∘Prod.fst) d (root r) (t r)}) ?_).trans h
  rintro x ⟨r,sx,hr⟩
  exact ⟨r,raw_reach_for_any_selector_is_real_doubled_walk cat next key sx x _ _ _ hr⟩

end
end JSP960.TrueFourCycle

