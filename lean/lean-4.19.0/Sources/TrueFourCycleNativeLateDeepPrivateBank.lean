module

public import TrueFourCycleNativeLateActualSixArm
public import TrueFourCycleNativeOwnPivotRowInvariant
public import TrueFourCycleNativeInitialUniqueDecodedPivot
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

/-! A deep exterior suffix has one deterministic bank of
paid ordinary indices, excluding only the stop seam and its
last marked pivot. When charged from the full left leg,
every side clock in this bank is literally replica zero;
the swap possible at the single pivot is unobservable there. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem private_stem_chain_index_length
    {g : Graph} {os : List Offer} {B : ℕ} (e : HostEdge g)
    (s : List (OfferType os)) (W : List (PrivateMember g os B))
    (h : IsPrivateStemChain e s W) :
    ∀ i : Fin W.length,W[i.val].1=e ∧ (callStem W[i.val].2.1).length=s.length+i.val := by
  induction W generalizing s with
  | nil => exact fun i=>Fin.elim0 i
  | cons a tail ih =>
    intro i
    have hA : a.1=e ∧ callStem a.2.1=s ∧ IsPrivateStemChain e (s++[a.2.2]) tail := h
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero,Nat.add_zero,hA.1,hA.2.1,and_self]
    | succ i =>
      have hLess : i<tail.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
      obtain ⟨hE,hL⟩ := ih (s++[a.2.2]) hA.2.2 ⟨i,hLess⟩
      simp only [List.length_append,List.length_singleton] at hL
      refine ⟨hE,?_⟩
      change (callStem tail[i].2.1).length=s.length+(i+1)
      omega

def deepPrivateSlots (l w : ℕ) : Finset (Fin w) :=
  Finset.univ.filter (fun i=>l < i.val ∧ i.val+1 < w)

theorem deep_private_slots_exact (l w : ℕ) :
    (deepPrivateSlots l w).card=w-l-2 := by
  classical
  let e : Fin w ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hEq : (deepPrivateSlots l w).map e=Finset.Ioo l (w-1) := by
    ext i
    simp only [Finset.mem_map,deepPrivateSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioo]
    constructor
    · rintro ⟨u,hu,hq⟩
      change u.val=i at hq
      exact ⟨hq ▸ hu.1,by omega⟩
    · rintro ⟨h₁,h₂⟩
      have hi : i<w := by omega
      refine ⟨⟨i,hi⟩,?_,rfl⟩
      change l < i ∧ i + 1 < w
      exact ⟨h₁,by omega⟩
  rw [←Finset.card_map e,hEq,Nat.card_Ioo]
  omega

theorem deep_private_slots_pay_all_but_three_suffix_positions (l w : ℕ) :
    w-(l-1)≤(deepPrivateSlots l w).card+3 := by
  rw [deep_private_slots_exact]; omega

set_option maxHeartbeats 5200000 in
theorem deep_stem_actual_private_prices_are_one_injective_clock_chain
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hQ : q≤B) (r : Call Root g os B) (hr : supportedFocus r) (s : ℝ)
    (x : ScopeKeys g os B ban Bool→ℝ) (hX : Function.Injective x)
    (Z : ScopedActiveRoute ban x (.inr (e,p)) q r s) :
    let W := routedPrivateMembers ban Z.path
    let addr := fun i : Fin W.length=>W[i.val].2
    let X := masterScoreSelector x Z.sx
    (W.length=(addressGateWord p).length) ∧
    (∀ i : Fin W.length,(W[i.val]).1=e ∧ (callStem (addr i).1).length=i.val) ∧
    (∀ i : Fin W.length,i.val+1<W.length → addr i≠p) ∧
    ∀ i j : Fin W.length,i.val<j.val → j.val+1<W.length →
      X (.inr (e,addr j))<X (.inr (e,addr i)) := by
  classical
  intro W addr X
  let Y := masterScoreSelector x Z.sy
  have hChain := named_start_private_suffix_has_full_stem_chain hw ban q hQ r hr s _ _ e p Z.path Z.route
  have hL (i : Fin W.length) : W[i.val].1=e ∧ (callStem (addr i).1).length=i.val := by
    simpa only [List.length_nil,Nat.zero_add] using private_stem_chain_index_length e [] W hChain i
  have hWord := routed_private_pivot_word_is_unique_from_any_named_start hw ban q hQ r hr s _ _ e p Z.path Z.route
  have hLen : W.length=(addressGateWord p).length := by
    have L := congrArg List.length (private_members_map_gate_is_routed_word ban Z.path)
    rw [List.length_map,hWord] at L
    exact L
  have hxP (i : Fin W.length) (hi : i.val+1<W.length) : addr i≠p := by
    intro hEq
    have hl := (hL i).2
    have hP : (addressGateWord p).length=(callStem p.1).length+1 := by simp [addressGateWord]
    rw [hEq] at hl
    omega
  have hMem (i : Fin W.length) : Sum.inr (e,addr i)∈Z.path := by
    apply (mem_routedPrivateMembers ban Z.path _).mp
    have hP : W[i.val]=(e,addr i) := Prod.ext (hL i).1 rfl
    rw [←hP]
    exact List.getElem_mem i.isLt
  refine ⟨hLen,hL,hxP,?_⟩
  intro i j hij hj
  by_contra hn
  have hLe := le_of_not_gt hn
  rcases lt_or_eq_of_le hLe with hLt|hEq
  · have hRev := actual_paid_private_clock_order_reverses_literal_address_depth hw ban q hQ
      r hr s X Y e p Z.path Z.route (addr i) (addr j) (hMem i) (hMem j)
      (hxP i (by omega)) (hxP j hj) hLt
    rw [(hL j).2,(hL i).2] at hRev
    omega
  · have hP : (.inr (e,addr i) : EffectiveScopedBase g os B ban)=.inr (e,addr j) := by
      exact congrArg Prod.fst (hX hEq)
    have hPair : (e,addr i)=(e,addr j) := Sum.inr.inj hP
    have hh := congrArg Prod.snd hPair
    change addr i=addr j at hh
    have hi := (hL i).2
    rw [hh,(hL j).2] at hi
    omega

theorem deep_full_leg_paid_row_uses_only_replica_zero
    (ban : Finset Offer) (e : HostEdge g) (p a : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : (nextCall a).history.back.length+q≤B) (ha : a≠p)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (pick : EffectiveScopedBase g os B ban→Bool)
    (hPick : ∀ k,k≠.inr (e,p)→pick k=false) :
    let c := attachCallTag e (nextCall a)
    let row := retainedSideCatalog {addressGateWord p} c
    privateRowPass row q (x (.inr (e,a),pick (.inr (e,a))))
      (fun v=>x (taggedAttachmentScopeEmbedding ban
        (v,pick (.inr (v.1.root,unitAddressOfTagged v))))) →
    privateRowPass row q (x (.inr (e,a),false))
      (fun v=>x (taggedAttachmentScopeEmbedding ban (v,false))) := by
  intro c row hPay
  let w := addressGateWord p
  let X := masterScoreSelector x pick
  let Y : EffectiveScopedBase g os B ban→ℝ := fun k=>x (k,false)
  have hp : ∀ f y,(.inr (e,p) : EffectiveScopedBase g os B ban)=.inr (f,y)→
      addressGateWord y<+:w := by
    intro f y he
    have h : p=y := congrArg Prod.snd (Sum.inr.inj he)
    rw [←h]
  have hAp : (.inr (e,a) : EffectiveScopedBase g os B ban)≠.inr (e,p) :=
    fun h=>ha (congrArg Prod.snd (Sum.inr.inj h))
  rw [hPick _ hAp] at hPay
  exact (actual_retained_paid_row_invariant_under_own_pivot_swap ban c (fun _=>w) q hCap
    (x (.inr (e,a),false)) (.inr (e,p)) hp X Y (fun k hk=>by simp [X,Y,masterScoreSelector,hPick k hk])).mp hPay

end
end JSP960.TrueFourCycle
