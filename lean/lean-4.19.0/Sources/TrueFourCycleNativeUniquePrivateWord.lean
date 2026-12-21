module

public import TrueFourCycleNativeChosenNamedPairPortfolio
@[expose] public section

/-! If two effective legs meet the same private pivot coordinate,
their entire private word is already determined by that coordinate.
Do not count two independent labelled suffixes after their common
attachment. This uses the genuine address bound before extending
the terminal word, not a truncated address equality. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def routedPrivateWord (ban : Finset Offer) (path : List (RealRoutedEffectiveAddress Root g os ban B)) :
    List (OfferType (trimOffers os ban)) :=
  path.filterMap (fun a=>match a with | .inl _=>none | .inr (_,q)=>some q.2)

set_option maxHeartbeats 2500000 in
theorem routed_private_path_last_word_from_literal_address
    (ban : Finset Offer) (e : HostEdge g)
    (k : ℕ) (c : Call Unit g (trimOffers os ban) B) (hCap : k+c.history.back.length≤B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    ∃ y : Address Unit g (trimOffers os ban) B,
      target=.inr (e,y) ∧ addressGateWord y=callStem c++routedPrivateWord ban path := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      have hC := (catalog_mem.mp ha).1
      have hLen : c.history.back.length<B := by omega
      rcases hMore with ⟨hPivot,rfl⟩|⟨_,_,_,hNext⟩
      · refine ⟨a,hPivot.symm,?_⟩
        simp [addressGateWord,routedPrivateWord,hC]
      · have hPush : (nextCall a).history.back=a.2::c.history.back := by
          rw [←hC]
          exact History.push_back_of_lt _ _ (hC.symm ▸ hLen)
        have hCap' : k+(nextCall a).history.back.length≤B := by
          rw [hPush,List.length_cons]
          omega
        obtain ⟨y,hY,hW⟩ := ih (nextCall a) hCap' (r (.inr (e,a))) r l rest hNext
        refine ⟨y,hY,?_⟩
        rw [hW,callStem_nextCall c a hC hLen]
        simp [routedPrivateWord]

set_option maxHeartbeats 3100000 in
theorem routed_private_pivot_word_is_unique_from_any_named_start
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (hCap : k≤B) (c : Call Root g os B) (hc : supportedFocus c) (s : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r s (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    routedPrivateWord ban path=addressGateWord y := by
  induction k generalizing c s l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,_,rfl,_⟩ := hN
        rcases hMore with ⟨hFalse,_⟩|⟨_,_,_,hNext⟩
        · cases hFalse
        · exact ih (Nat.le_of_succ_le hCap) (nextCall a) (eager_child_supported a.1 a.2)
            (r (.inl a)) r l rest hNext
      | inr hP =>
        obtain ⟨f,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban f T hOff
        have hA : a.1.history.back=[] := rfl
        rcases hMore with ⟨hEq,rfl⟩|⟨_,_,_,hNext⟩
        · have hE : (f,a)=(e,y) := Sum.inr.inj hEq
          have hy : a=y := congrArg Prod.snd hE
          rw [←hy]
          simp [routedPrivateWord,addressGateWord,callStem,hA,a]
        · have hB : 0<B := by omega
          have hLen : a.1.history.back.length<B := by simpa [hA] using hB
          have hPush : (nextCall a).history.back=[a.2] := by
            change (a.1.history.push a.2).back=[a.2]
            rw [History.push_back_of_lt _ _ hLen,hA]
          have hCap' : k+(nextCall a).history.back.length≤B := by
            rw [hPush,List.length_singleton]
            omega
          obtain ⟨z,hZ,hW⟩ := routed_private_path_last_word_from_literal_address ban f k
            (nextCall a) hCap' (r (.inr (f,a))) r l (.inr (e,y)) rest hNext
          have ho : y=z := congrArg Prod.snd (Sum.inr.inj hZ)
          rw [ho,hW]
          simp [routedPrivateWord,callStem,hPush]; rfl

end
end JSP960.TrueFourCycle

