module

public import TrueFourCycleNativeInitialWordCount
public import TrueFourCycleNativePrivateRouteDecode
@[expose] public section

/-! The post-stop uncertainty on an exterior pivotal branch is
one ordinary catalogue suffix, not a product of the two active
lanes. A fixed prefix determines its end call and carries no
further catalogue-width charge. Named core gates are absent
from this suffix enumeration. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def privateEndCall (c : Call Unit g os B) : List (OfferType os) → Call Unit g os B
  | [] => c
  | T::w => privateEndCall (nextCall (c,T)) w

theorem private_end_call_supported_of_positive (c : Call Unit g os B) (h : supportedFocus c)
    (w : List (OfferType os)) : supportedFocus (privateEndCall c w) := by
  induction w generalizing c with
  | nil => exact h
  | cons a w ih => exact ih _ (eager_child_supported c a)

theorem catalogue_word_append_exact_private_end (c : Call Unit g os B)
    (v w : List (OfferType os)) :
    v++w∈boundedCatalogueWords catalog nextCall Prod.snd c (v++w).length ↔
      v∈boundedCatalogueWords catalog nextCall Prod.snd c v.length ∧
      w∈boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c v) w.length := by
  classical
  induction v generalizing c with
  | nil => simp [boundedCatalogueWords,privateEndCall]
  | cons a v ih =>
    have hCons (tail : List (OfferType os)) :
        a::tail∈boundedCatalogueWords catalog nextCall Prod.snd c (a::tail).length ↔
          (c,a)∈catalog c ∧
          tail∈boundedCatalogueWords catalog nextCall Prod.snd (nextCall (c,a)) tail.length := by
      simp only [List.length_cons,boundedCatalogueWords,Finset.mem_biUnion,List.mem_toFinset,Finset.mem_image]
      constructor
      · rintro ⟨o,ho,ys,hys,hEq⟩
        have h := List.cons.inj hEq
        have hAddr : o=(c,a) := Prod.ext (catalog_mem.mp ho).1 h.1
        rw [h.2] at hys
        exact ⟨hAddr ▸ ho,hAddr ▸ hys⟩
      · rintro ⟨ha,h⟩
        exact ⟨(c,a),ha,tail,h,rfl⟩
    rw [List.cons_append,hCons,hCons,ih]
    change _ ∧ _ ∧ _ ↔ (_ ∧ _) ∧ _
    exact and_assoc.symm

theorem private_catalogue_suffix_uses_only_remaining_width
    (hw : ∀ T∈os.toFinset,Eligible g T) (D : ℕ)
    (hD : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    (c : Call Unit g os B) (hc : supportedFocus c)
    (v : List (OfferType os)) (m : ℕ) :
    let S := boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c v) m
    S.card≤(3*D)^m ∧
    ∀ w : List (OfferType os),w.length=m →
      v++w∈boundedCatalogueWords catalog nextCall Prod.snd c (v++w).length → w∈S := by
  intro S
  refine ⟨actual_private_catalogue_word_count hw D hD m _ (private_end_call_supported_of_positive c hc v),?_⟩
  intro w hl h
  change w∈boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c v) m
  rw [←hl]
  exact ((catalogue_word_append_exact_private_end c v w).mp h).2

set_option maxHeartbeats 2900000 in
theorem two_actual_active_exterior_lanes_have_one_suffix_after_the_known_word
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (D : ℕ) (hD : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hw T (List.mem_toFinset.mpr ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1))).offers e).card≤D)
    (k : Fin 2→ℕ) (hCap : ∀ j,k j≤B)
    (root : Fin 2→Call Root g os B) (hSupp : ∀ j,supportedFocus (root j))
    (t : Fin 2→ℝ) (l r : Fin 2→RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (path : Fin 2→List (RealRoutedEffectiveAddress Root g os ban B))
    (hp : ∀ j,PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,p)) (k j) (l j) (r j) (t j)
      (realRoutedEffectiveCatalogue ban (.inl (root j))) (path j))
    (v : List (OfferType (trimOffers os ban))) (hv : v<+:addressGateWord p) :
    let m := (addressGateWord p).length-v.length
    let c := rootCall (L:=B) () {e}
    let S := boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c v) m
    ∃ w∈S,S.card≤(3*D)^m ∧ w.length=m ∧
      ∀ j, routedPrivateWord ban (path j)=v++w ∧
        routedPrivateMembers ban (path j)=decodePrivateRoute e c (v++w) := by
  classical
  intro m c S
  obtain ⟨w,hwv⟩ := hv
  have hw' : ∀ T∈(trimOffers os ban).toFinset,Eligible g T :=
    fun T hT=>hw T (List.mem_toFinset.mpr ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)
  have hwL : w.length=m := by
    change w.length=(addressGateWord p).length-v.length
    rw [←hwv,List.length_append]
    omega
  have hW (j : Fin 2) : routedPrivateWord ban (path j)=v++w := by
    rw [hwv]
    exact routed_private_pivot_word_is_unique_from_any_named_start hw ban (k j) (hCap j)
      (root j) (hSupp j) (t j) (l j) (r j) e p (path j) (hp j)
  have hC : supportedFocus c := by change ({e}:Finset (HostEdge g)).card≤1; simp
  obtain ⟨hCard,hPut⟩ := private_catalogue_suffix_uses_only_remaining_width hw' D hD c hC v m
  have hm := named_start_private_word_is_actual_catalogue_word hw ban (k 0) (root 0) (hSupp 0)
    (t 0) (l 0) (r 0) e p (path 0) (hp 0) (hCap 0)
  change routedPrivateWord ban (path 0)∈boundedCatalogueWords catalog nextCall Prod.snd c
    (routedPrivateWord ban (path 0)).length at hm
  rw [hW 0] at hm
  refine ⟨w,hPut w hwL hm,hCard,hwL,?_⟩
  intro j
  refine ⟨hW j,?_⟩
  rw [←hW j]
  exact actual_named_route_private_suffix_decodes_from_tag_and_word hw ban (k j) (hCap j)
    (root j) (hSupp j) (t j) (l j) (r j) e p (path j) (hp j)

end
end JSP960.TrueFourCycle
