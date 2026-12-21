module

public import TrueFourCycleNativeRoutedPrivatePayment
@[expose] public section

/-! One paid private suffix has a linearly ordered physical word.
Its addresses are never identified by a truncated history; all
nonpivot child stems are strict, distinct prefixes of the pivot
word and hence admit mutually disjoint retained side cones. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev PrivateMember (g : Graph) (os : List Offer) (B : ℕ) :=
  HostEdge g×Address Unit g os B

def routedPrivateMembers (ban : Finset Offer)
    (L : List (RealRoutedEffectiveAddress Root g os ban B)) :
    List (PrivateMember g (trimOffers os ban) B) :=
  L.filterMap (fun a=>match a with | .inl _=>none | .inr ea=>some ea)

theorem mem_routedPrivateMembers (ban : Finset Offer)
    (L : List (RealRoutedEffectiveAddress Root g os ban B))
    (a : PrivateMember g (trimOffers os ban) B) :
    a∈routedPrivateMembers ban L ↔ Sum.inr a∈L := by
  unfold routedPrivateMembers
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨q,hq,he⟩
    cases q with
    | inl _ => simp at he
    | inr q =>
      simp only [Option.some.injEq] at he
      simpa only [he] using hq
  · exact fun h=>⟨.inr a,h,rfl⟩

def IsPrivateStemChain {g : Graph} {os : List Offer} {B : ℕ}
    (e : HostEdge g) (stem : List (OfferType os)) :
    List (PrivateMember g os B) → Prop
  | [] => True
  | (f,a)::tail => f=e ∧ callStem a.1=stem ∧
      IsPrivateStemChain e (stem++[a.2]) tail

theorem private_stem_chain_mem
    {g : Graph} {os : List Offer} {B : ℕ}
    (e : HostEdge g) (s : List (OfferType os)) (L : List (PrivateMember g os B))
    (h : IsPrivateStemChain e s L) :
    ∀ a∈L,a.1=e ∧ s<+:callStem a.2.1 := by
  induction L generalizing s with
  | nil => intro a ha; simp at ha
  | cons b L ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨h.1,h.2.1.symm ▸ List.prefix_refl _⟩
    · have hA := ih _ h.2.2 a ha
      exact ⟨hA.1,(List.prefix_append s [b.2.2]).trans hA.2⟩

theorem private_stem_chain_lengths_pairwise
    {g : Graph} {os : List Offer} {B : ℕ}
    (e : HostEdge g) (s : List (OfferType os)) (L : List (PrivateMember g os B))
    (h : IsPrivateStemChain e s L) :
    L.Pairwise (fun a b=>(callStem a.2.1).length < (callStem b.2.1).length) := by
  induction L generalizing s with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    apply List.Pairwise.cons ?_ (ih _ h.2.2)
    intro b hb
    have hs := (private_stem_chain_mem e _ L h.2.2 b hb).2.length_le
    have eq : callStem a.2.1=s := h.2.1
    rw [eq]
    simp only [List.length_append,List.length_singleton] at hs
    omega

theorem private_stem_chain_terminal_prefix
    {g : Graph} {os : List Offer} {B : ℕ}
    (e : HostEdge g) (s : List (OfferType os)) (L : List (PrivateMember g os B))
    (h : IsPrivateStemChain e s L) :
    ∀ a∈L,addressGateWord a.2<+:(s++L.map (fun b=>b.2.2)) := by
  induction L generalizing s with
  | nil => intro a ha; simp at ha
  | cons b L ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have he : callStem a.2.1=s := h.2.1
      change callStem a.2.1++[a.2.2]<+:(s++a.2.2::L.map (fun b=>b.2.2))
      rw [he]
      exact (List.prefix_append_right_inj s).mpr (List.prefix_append [a.2.2] _)
    · have hB := ih (s++[b.2.2]) h.2.2 a ha
      simpa [List.append_assoc] using hB

theorem private_members_map_gate_is_routed_word (ban : Finset Offer)
    (L : List (RealRoutedEffectiveAddress Root g os ban B)) :
    (routedPrivateMembers ban L).map (fun a=>a.2.2)=routedPrivateWord ban L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a <;> simp [routedPrivateMembers,routedPrivateWord] at * <;> rw [ih]

set_option maxHeartbeats 3000000 in
theorem routed_private_call_produces_full_stem_chain
    (ban : Finset Offer) (e : HostEdge g) (k : ℕ)
    (c : Call Unit g (trimOffers os ban) B) (hCap : k+c.history.back.length≤B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    IsPrivateStemChain e (callStem c) (routedPrivateMembers ban path) := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      have hC := (catalog_mem.mp ha).1
      have hL : c.history.back.length<B := by omega
      change e=e ∧ callStem a.1=callStem c ∧
        IsPrivateStemChain e (callStem c++[a.2]) (routedPrivateMembers ban rest)
      refine ⟨rfl,congrArg callStem hC,?_⟩
      rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
      · trivial
      · have hPush : (nextCall a).history.back=a.2::c.history.back := by
          rw [←hC]
          exact History.push_back_of_lt _ _ (hC.symm ▸ hL)
        have hCap' : k+(nextCall a).history.back.length≤B := by
          rw [hPush,List.length_cons]
          omega
        rw [←callStem_nextCall c a hC hL]
        exact ih (nextCall a) hCap' (r (.inr (e,a))) r l rest hTail

set_option maxHeartbeats 4200000 in
theorem named_start_private_suffix_has_full_stem_chain
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (hCap : k≤B) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    IsPrivateStemChain e [] (routedPrivateMembers ban path) := by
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
        rcases hMore with ⟨hFalse,_⟩|⟨_,_,_,hTail⟩
        · cases hFalse
        · exact ih (Nat.le_of_succ_le hCap) (nextCall a) (eager_child_supported a.1 a.2)
            (r (.inl a)) r l rest hTail
      | inr hP =>
        obtain ⟨f,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban f T hOff
        have hA : a.1.history.back=[] := rfl
        change f=e ∧ callStem a.1=[] ∧
          IsPrivateStemChain e ([]++[a.2]) (routedPrivateMembers ban rest)
        refine ⟨?_,rfl,?_⟩
        · rcases hMore with ⟨he,_⟩|⟨_,_,_,hTail⟩
          · exact congrArg Prod.fst (Sum.inr.inj he)
          · have hB : 0<B := by omega
            have hLen : a.1.history.back.length<B := by simpa [hA] using hB
            have hPush : (nextCall a).history.back=[a.2] := by
              change (a.1.history.push a.2).back=[a.2]
              rw [History.push_back_of_lt _ _ hLen,hA]
            have hCap' : k+(nextCall a).history.back.length≤B := by
              rw [hPush,List.length_singleton]
              omega
            obtain ⟨z,hZ,_⟩ := routed_private_path_last_word_from_literal_address ban f k
              (nextCall a) hCap' (r (.inr (f,a))) r l (.inr (e,y)) rest hTail
            exact congrArg Prod.fst (Sum.inr.inj hZ).symm
        · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hTail⟩
          · trivial
          · have hB : 0<B := by omega
            have hLen : a.1.history.back.length<B := by simpa [hA] using hB
            have hPush : (nextCall a).history.back=[a.2] := by
              change (a.1.history.push a.2).back=[a.2]
              rw [History.push_back_of_lt _ _ hLen,hA]
            have hCap' : k+(nextCall a).history.back.length≤B := by
              rw [hPush,List.length_singleton]
              omega
            obtain ⟨z,hZ,_⟩ := routed_private_path_last_word_from_literal_address ban f k
              (nextCall a) hCap' (r (.inr (f,a))) r l (.inr (e,y)) rest hTail
            have he : e=f := congrArg Prod.fst (Sum.inr.inj hZ)
            rw [he]
            have hStem : callStem (nextCall a)=[]++[a.2] := by simp [callStem,hPush]
            rw [←hStem]
            exact routed_private_call_produces_full_stem_chain ban f k (nextCall a)
              hCap' (r (.inr (f,a))) r l (.inr (e,y)) rest hTail

end
end JSP960.TrueFourCycle

