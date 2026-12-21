module

public import TrueFourCycleNativeInitialSectorNormalization
@[expose] public section

/-! The named part of each real active leg moves monotonically
through its physical link. This is required before a paid
subsequence can be ordered using only a constant-size
interleaving alphabet: arbitrary permutations of named gates
would destroy the clock factorial. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def routedNamedOrdinals (ban : Finset Offer) (τ : Fin L→OfferType os)
    (path : List (RealRoutedEffectiveAddress Root g os ban B)) : List (Fin L) := by
  classical
  exact path.filterMap (fun a=>match a with
    | .inl a => if h : ∃ j,a.2=τ j then some h.choose else none
    | .inr _ => none)

theorem private_start_has_no_routed_named_ordinals
    (ban : Finset Offer) (τ : Fin L→OfferType os) (e : HostEdge g) (k : ℕ)
    (c : Call Unit g (trimOffers os ban) B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    routedNamedOrdinals ban τ path=[] := by
  cases he : routedNamedOrdinals ban τ path with
  | nil => rfl
  | cons j u =>
    have hm : j∈routedNamedOrdinals ban τ path := by simp [he]
    unfold routedNamedOrdinals at hm
    obtain ⟨a,ha,hVal⟩ := List.mem_filterMap.mp hm
    obtain ⟨q,rfl⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e k c t l r target path h a ha
    simp at hVal

set_option maxHeartbeats 3800000 in
theorem named_ordinals_actually_rise_along_direction
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (k : ℕ) (c : Call Root g os B) (p : Fin (L+1))
    (hc : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (t : ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    let inds := routedNamedOrdinals ban τ path
    (∀ j∈inds,routedConeProgress dir p≤routedNamedRank dir j) ∧
    inds.Pairwise (fun i j=>routedNamedRank dir i<routedNamedRank dir j) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  intro inds
  induction k generalizing c t l r p path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hSup o ho with
      | inl hN =>
        obtain ⟨a,ha,rfl,hBanA⟩ := hN
        obtain ⟨j,hj⟩ := (hBan a.2.val (List.mem_toFinset.mp a.2.property)).mp hBanA
        have he : a.2=τ j := Subtype.ext hj.symm
        have hInh : ∃ i,a.2=τ i := ⟨j,he⟩
        have hC : hInh.choose=j := named_cone_offers_distinct v vs hv τ hτ
          (hInh.choose_spec.symm.trans he)
        obtain ⟨hPos,hNext⟩ := routed_port_next_named_progress P dir v vs hv _ hτ hc ha j hj.symm
        let q := if dir then j.succ else j.castSucc
        have hRanks := routed_named_gate_progress_eq_rank dir j
        have hBefore : routedConeProgress dir p=routedNamedRank dir j := hPos.symm ▸ hRanks.1
        rw [show inds=j::routedNamedOrdinals ban τ rest by
          simp [inds,routedNamedOrdinals,hInh,hC]]
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hR⟩
        · simp [routedNamedOrdinals,hBefore]
        · have hA := ih (nextCall a) q hNext (eager_child_supported a.1 a.2) r l (r (.inl a)) rest hR
          simp only [List.mem_cons,List.pairwise_cons]
          refine ⟨?_,⟨?_,hA.2⟩⟩
          · intro i hi
            rcases hi with rfl|hi
            · exact hBefore.le
            · have hBi := hA.1 i hi
              change routedConeProgress dir q≤_ at hBi
              have hAfter : routedConeProgress dir q=routedNamedRank dir j+1 := hRanks.2
              omega
          · intro i hi
            have hBi := hA.1 i hi
            have hAfter : routedConeProgress dir q=routedNamedRank dir j+1 := hRanks.2
            omega
      | inr hP =>
        obtain ⟨e,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        have he : inds=routedNamedOrdinals ban τ rest := rfl
        rw [he]
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hR⟩
        · simp [routedNamedOrdinals]
        · rw [private_start_has_no_routed_named_ordinals ban τ e k (nextCall a)
            (r (.inr (e,a))) r l target rest hR]
          simp

end
end JSP960.TrueFourCycle

