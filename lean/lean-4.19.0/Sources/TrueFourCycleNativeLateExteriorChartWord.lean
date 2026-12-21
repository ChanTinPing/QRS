module

public import TrueFourCycleNativeLateDecodedMarkedFrontier
public import TrueFourCycleNativeInitialUniqueDecodedPivot
@[expose] public section

/-! The first private port of an exterior pivot belongs to the
declared induced core, for either a cone or a tetrahedron. Once
the cutoff chart has named its old frontier, the residual words
and their unique pivot can be counted by the remaining private
catalogue length alone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 6000000 in
theorem outside_paired_route_tag_is_in_any_named_seed
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban→faceEdges T⊆seed)
    (k : ℕ) (hCap : k≤B) (c : Call Root g os B) (hC : (physicalCall c).focus⊆seed)
    (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    e.val∈seed := by
  classical
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  let P := actualPresentation Root g os B hinit
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      have hAll := h
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,hCat,rfl,hName⟩ := hN
        rcases hMore with ⟨hFalse,_⟩|⟨_,_,_,hR⟩
        · cases hFalse
        · have hC' : (physicalCall (nextCall a)).focus⊆seed := by
            change (P.data (P.next a)).focus⊆_
            rw [P.childFocus c a hCat]
            exact Finset.sdiff_subset.trans (hBan _ (List.mem_toFinset.mp a.2.property) hName)
          exact ih (Nat.le_of_succ_le hCap) (nextCall a) hC' (eager_child_supported a.1 a.2)
            (r (.inl a)) r l rest hR
      | inr hP =>
        obtain ⟨f,T,hOff,_,hF,_,rfl⟩ := hP
        have hChain := named_start_private_suffix_has_full_stem_chain hw ban (k+1)
          hCap c hc t l r e y _ hAll
        rw [←hChain.1]
        exact hC ((physicalFocus_mem_iff c f).mpr hF)

def decodedExteriorOldPrefix (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Option Edge) :
    Option (List (OfferType (trimOffers os ban))) :=
  match z with
  | none => some []
  | some a => decodedOldWord seed ban rows marks a

def exteriorChartWordSet (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Option Edge) (e : HostEdge g) (k : ℕ) :
    Finset (List (OfferType (trimOffers os ban))) := by
  classical
  let c : Call Unit g (trimOffers os ban) B := rootCall () {e}
  exact ((decodedExteriorOldPrefix (os:=os) seed ban rows marks z).toList.toFinset).biUnion
    (fun w=>boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c w) k)

def exteriorChartMark (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Option Edge) (e : HostEdge g)
    (w : List (OfferType (trimOffers os ban))) : Option (EffectiveScopedBase g os B ban) :=
  (decodedExteriorOldPrefix (os:=os) seed ban rows marks z).bind fun v=>
    (decodePrivateRoute e (rootCall (L:=B) () {e}) (v++w)).getLast?.map Sum.inr

set_option maxHeartbeats 4800000 in
theorem stopped_exterior_chart_counts_one_suffix_and_recovers_actual_pivot
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban→faceEdges T⊆seed)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Option Edge)
    (q : ℕ) (hQ : q≤B) (c : Call Root g os B) (hC : (physicalCall c).focus⊆seed)
    (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) q l r t (realRoutedEffectiveCatalogue ban (.inl c)) path)
    (D : ℕ) (hD : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
    (v : List (OfferType (trimOffers os ban)))
    (hCode : decodedExteriorOldPrefix seed ban rows marks z=some v) (hv : v<+:addressGateWord y) :
    let k := (addressGateWord y).length-v.length
    let S := exteriorChartWordSet (g:=g) (os:=os) (B:=B) seed ban rows marks z e k
    e.val∈seed ∧ S.card≤(3*D)^k ∧
      ∃ w∈S,v++w=addressGateWord y ∧ exteriorChartMark seed ban rows marks z e w=some (.inr (e,y)) := by
  classical
  intro k S
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  let hw' : ∀ T∈(trimOffers os ban).toFinset,Eligible g T :=
    fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1
  let root : Call Unit g (trimOffers os ban) B := rootCall () {e}
  have hRoot : supportedFocus root := by change ({e}:Finset (HostEdge g)).card≤1; simp
  have hS : S=boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall root v) k := by
    simp [S,exteriorChartWordSet,hCode,root]
  obtain ⟨w,hW⟩ := hv
  have hL : w.length=k := by dsimp [k]; rw [←hW,List.length_append]; omega
  obtain ⟨hCard,hCount⟩ := private_catalogue_suffix_uses_only_remaining_width hw' D hD root hRoot v k
  have hEW := routed_private_pivot_word_is_unique_from_any_named_start hw ban q hQ c hc t l r e y path h
  have hWord := named_start_private_word_is_actual_catalogue_word hw ban q c hc t l r e y path h hQ
  dsimp only at hWord
  change routedPrivateWord ban path∈boundedCatalogueWords catalog nextCall Prod.snd root
    (routedPrivateWord ban path).length at hWord
  rw [hEW,←hW] at hWord
  have hMark := shared_private_pivot_is_decoded_from_one_charged_word hw ban q hQ c hc t l r e y path h
  rw [hEW,←hW] at hMark
  refine ⟨outside_paired_route_tag_is_in_any_named_seed hinit seed ban hBan q hQ c hC hc t l r e y path h,
    hS.symm ▸ hCard,⟨w,hS.symm ▸ hCount w hL hWord,hW,?_⟩⟩
  simp [exteriorChartMark,hCode,hMark]

end
end JSP960.TrueFourCycle
