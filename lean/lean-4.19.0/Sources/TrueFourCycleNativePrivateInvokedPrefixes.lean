module

public import TrueFourCycleNativeAncestorGateRead
public import TrueFourCycleNativeNonfinalPortPayment
@[expose] public section

/-! If a stopped query has read a deeper private word, every
proper prefix of that word was actually invoked in the same
attachment, not merely eagerly observed. This is the old payment
side of the private-word cut. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def OldPrivateInvokeWord (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (xs : List (Action (Call R g os B) (Address R g os B))) (w : List (OfferType (trimOffers os ban))) : Prop :=
  ∃ c o,Action.invoke c o∈xs ∧ ∃ ho : o.2.val∉ban,
    logicalSeedPort seed ban o=some e ∧ addressGateWord (logicalPrivateAddress ban e o ho)=w

set_option maxHeartbeats 1800000 in
theorem proper_private_history_prefix_was_invoked_in_same_attachment
    (seed : Finset Edge) (ban : Finset Offer)
    (roots : Set (Call R g os B)) (xs : List (Action (Call R g os B) (Address R g os B)))
    (h : Causal nextCall (roots,∅) xs)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ c o,Action.read c o∈xs → o.1=c)
    (hCap : ∀ c o,Action.invoke c o∈xs → c.history.back.length<B) :
    ∀ c o,Action.read c o∈xs → ∀ (ho : o.2.val∉ban) (e : HostEdge g),
      logicalSeedPort seed ban o=some e →
      ∀ w : List (OfferType (trimOffers os ban)),w≠[]→
        w<+:addressGateWord (logicalPrivateAddress ban e o ho)→
        w.length<(addressGateWord (logicalPrivateAddress ban e o ho)).length→OldPrivateInvokeWord seed ban e xs w := by
  classical
  let Good (c : Call R g os B) := ∀ (T : OfferType os) (e : HostEdge g),
    logicalSeedPort seed ban (c,T)=some e → ∀ w,w≠[]→w<+:privateCallWord ban c→
      OldPrivateInvokeWord seed ban e xs w
  have hStart : ReadyGood Good (roots,(∅ : Set (Call R g os B×Address R g os B))) := by
    refine ⟨?_,by simp⟩
    intro c hc T e hE w hw hW
    have hL := hW.length_le
    simp [privateCallWord,hRoot c hc,ordinaryPrivateTail] at hL
    exact (hw hL).elim
  have hStep : ∀ c o,Action.invoke c o∈xs → Good c → Good (nextCall o) := by
    intro c o hv hG T e hE w hw hW
    have hSeen := invoke_member_keeps_caller_read h hv
    have hEq := hRead c o hSeen
    have hLen : o.1.history.back.length<B := hEq.symm ▸ hCap c o hv
    by_cases hT : o.2.val∈ban
    · have hL := hW.length_le
      simp [privateCallWord,ordinaryPrivateTail_named_next_empty ban o hT] at hL
      exact (hw hL).elim
    · have hPort : logicalSeedPort seed ban o=some e :=
        (logicalSeedPort_along_private_child seed ban o hT hLen T).symm.trans hE
      have hWord : privateCallWord ban (nextCall o)=privateCallWord ban o.1++[trimmedPresentType ban o.2 hT] := by
        unfold privateCallWord
        change (ordinaryPrivateTail ban (o.1.history.push o.2).back).reverse=_
        rw [History.push_back_of_lt _ _ hLen,ordinaryPrivateTail,dite_eq_right hT,List.reverse_cons]
      rw [hWord,hEq] at hW
      by_cases hShort : w.length≤(privateCallWord ban c).length
      · exact hG o.2 e ((show o=(c,o.2) from Prod.ext hEq rfl) ▸ hPort) w hw
          ((List.isPrefix_append_of_length hShort).mp hW)
      · have hL := hW.length_le
        simp only [List.length_append,List.length_singleton] at hL
        refine ⟨c,o,hv,hT,hPort,?_⟩
        rw [private_read_word_eq,hEq]
        exact (hW.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm
  have hGood := (h.good_callers hStart hStep).1
  intro c o hO ho e hPort w hw hW hProper
  have hEq := hRead c o hO
  rw [private_read_word_eq,hEq] at hW hProper
  simp only [List.length_append,List.length_singleton] at hProper
  have hShort : w.length≤(privateCallWord ban c).length := by omega
  have hC : (c,o.2)=o := Prod.ext hEq.symm rfl
  exact hGood c o hO o.2 e (hC.symm ▸ hPort) w hw ((List.isPrefix_append_of_length hShort).mp hW)

theorem old_private_word_cut_initial_segment
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (roots : Set (Call R g os B)) (xs : List (Action (Call R g os B) (Address R g os B)))
    (h : Causal nextCall (roots,∅) xs)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ c o,Action.read c o∈xs → o.1=c)
    (hCap : ∀ c o,Action.invoke c o∈xs → c.history.back.length<B)
    (word : List (OfferType (trimOffers os ban))) :
    ∃ b≤word.length,
      (∀ i : ℕ, 0 < i → i ≤ word.length →
        (OldPrivateReadWord seed ban e xs (word.take i)↔i≤b)) ∧
      (∀ i : ℕ, 0 < i → i < b → OldPrivateInvokeWord seed ban e xs (word.take i)) := by
  classical
  let S := (Finset.range (word.length+1)).filter
    (fun j=>j=0 ∨ OldPrivateReadWord seed ban e xs (word.take j))
  have hN : S.Nonempty := ⟨0,by simp [S]⟩
  obtain ⟨b,hb,hMax⟩ := Finset.exists_max_image S id hN
  obtain ⟨hB,hW⟩ := Finset.mem_filter.mp hb
  have hbCap : b≤word.length := Nat.le_of_lt_succ (Finset.mem_range.mp hB)
  have hAll (i : ℕ) (hi : i≤b) : word.take i<+:word.take b := by
    have hTake := List.take_prefix i (word.take b)
    simpa only [List.take_take,min_eq_left hi] using hTake
  have hNE (i : ℕ) (hi : 0 < i) (hLen : i≤word.length) : word.take i≠[] := by
    intro hNil
    have hL := congrArg List.length hNil
    simp [List.length_take,Nat.min_eq_left hLen,hi.ne'] at hL
  have hInv (i : ℕ) (hi : 0 < i) (hib : i < b) : OldPrivateInvokeWord seed ban e xs (word.take i) := by
    rcases hW with hZ|hY
    · omega
    obtain ⟨c,o,hO,ho,hP,hWord⟩ := hY
    have hh : (word.take i).length<(addressGateWord (logicalPrivateAddress ban e o ho)).length := by
      rw [hWord,List.length_take,List.length_take,Nat.min_eq_left hbCap,Nat.min_eq_left (hib.le.trans hbCap)]
      exact hib
    exact proper_private_history_prefix_was_invoked_in_same_attachment seed ban roots xs h
      hRoot hRead hCap c o hO ho e hP _ (hNE i hi (hib.le.trans hbCap)) (hWord.symm ▸ hAll i hib.le) hh
  refine ⟨b,hbCap,?_,hInv⟩
  intro i hi hiLen
  constructor
  · intro hv
    exact hMax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiLen),Or.inr hv⟩)
  · intro hib
    rcases eq_or_lt_of_le hib with rfl|hlt
    · exact hW.resolve_left hi.ne'
    · obtain ⟨c,o,hO,ho,hP,hWord⟩ := hInv i hi hlt
      exact ⟨c,o,invoke_member_keeps_caller_read h hO,ho,hP,hWord⟩

theorem private_word_paid_at_next_old_invocation
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (word : List (OfferType (trimOffers os ban))) (i : ℕ) (hI : i<word.length)
    (old : List (Action (Call R g os B) (Address R g os B)))
    (root : Call R g os B) (k : ℕ) (get : Address R g os B→ℝ) (t : ℝ)
    (hPref : old<+:(timed get catalog nextCall k root t).1)
    (hRaw : ¬RawReach get catalog nextCall k root t)
    (hSeen : OldPrivateInvokeWord seed ban e old (word.take (i+1))) :
    ∃ c o,Action.invoke c o∈old ∧ privateCallWord ban o.1=word.take i ∧
      (timed get catalog nextCall k c (get o)).1⊆old ∧
      (timed get catalog nextCall k c (get o)).2=true := by
  obtain ⟨c,o,hO,ho,hP,hW⟩ := hSeen
  obtain ⟨before,after,hAt,hBefore⟩ := oldPrefix_membership_extracts_entire_preceding_assay hPref hO
  have hPay := actual_timed_positional_captured_prefix get catalog nextCall k root t hRaw hAt
  refine ⟨c,o,hO,?_,fun a ha=>hBefore (hPay.2 ha),hPay.1⟩
  rw [private_read_word_eq] at hW
  have hLen := congrArg List.length hW
  simp only [List.length_append,List.length_singleton,List.length_take,
    Nat.min_eq_left (Nat.succ_le_of_lt hI)] at hLen
  have hLen' : (privateCallWord ban o.1).length=i := by omega
  apply (List.prefix_iff_eq_take.mp ?_).trans
  · rw [hLen']
  · exact ((show privateCallWord ban o.1<+:privateCallWord ban o.1++[trimmedPresentType ban o.2 ho] from ⟨_,rfl⟩).trans
      (hW.symm ▸ List.take_prefix (i+1) word))

end
end JSP960.TrueFourCycle

