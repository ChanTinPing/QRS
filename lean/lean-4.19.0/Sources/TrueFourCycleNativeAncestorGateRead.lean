module

public import TrueFourCycleNativeRetainedReplica
public import TrueFourCycleNativeActualLateScopeAdmission
@[expose] public section

/-! A fixed stopped eager transcript cannot have read a deep word
without reading its ancestral gate. This holds for the *stopped*
prefix, not only a completed recursive call. The last eager clock
need not have been invoked, and does not enroll its third label. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem invoke_member_keeps_caller_read
    {O C : Type*} {next : O→C} {roots : Set C} {xs : List (Action C O)}
    (h : Causal next (roots,∅) xs) {c : C} {o : O}
    (ho : Action.invoke c o∈xs) :
    Action.read c o∈xs := by
  obtain ⟨pre,post,he⟩ := List.append_of_mem ho
  have h' : Causal next (roots,∅) (pre++Action.invoke c o::post) := he ▸ h
  exact he.symm ▸ List.mem_append_left _ h'.invoke_has_read

theorem full_history_prefix_was_read
    (roots : Set (Call R g os B)) (xs : List (Action (Call R g os B) (Address R g os B)))
    (h : Causal nextCall (roots,∅) xs)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ c o,Action.read c o∈xs → o.1=c)
    (hCap : ∀ c o,Action.invoke c o∈xs → c.history.back.length<B) :
    ∀ c o,Action.read c o∈xs →
      ∀ w : List (OfferType os),w≠[]→w<+:addressGateWord o →
        ∃ d p,Action.read d p∈xs ∧ addressGateWord p=w := by
  let Good (c : Call R g os B) :=
    ∀ w : List (OfferType os),w≠[]→w<+:callStem c →
      ∃ d p,Action.read d p∈xs ∧ addressGateWord p=w
  have hStart : ReadyGood Good (roots,(∅ : Set (Call R g os B×Address R g os B))) := by
    refine ⟨?_,by simp⟩
    intro c hc w hw hW
    have hL := hW.length_le
    simp [callStem,hRoot c hc] at hL
    exact (hw hL).elim
  have hStep : ∀ c o,Action.invoke c o∈xs → Good c → Good (nextCall o) := by
    intro c o ho hC w hw hW
    have hSeen := invoke_member_keeps_caller_read h ho
    have hEq := hRead c o hSeen
    rw [callStem_nextCall c o hEq (hCap c o ho)] at hW
    by_cases hShort : w.length≤(callStem c).length
    · exact hC w hw ((List.isPrefix_append_of_length hShort).mp hW)
    · have hL := hW.length_le
      simp only [List.length_append,List.length_singleton] at hL
      refine ⟨c,o,hSeen,?_⟩
      unfold addressGateWord
      rw [hEq]
      exact (hW.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm
  have hGood := (h.good_callers hStart hStep).1
  intro c o ho w hw hW
  have hEq := hRead c o ho
  unfold addressGateWord at hW
  rw [hEq] at hW
  by_cases hShort : w.length≤(callStem c).length
  · exact hGood c o ho w hw ((List.isPrefix_append_of_length hShort).mp hW)
  · have hL := hW.length_le
    simp only [List.length_append,List.length_singleton] at hL
    refine ⟨c,o,ho,?_⟩
    unfold addressGateWord
    rw [hEq]
    exact (hW.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm

theorem absent_gate_word_excludes_whole_old_cone
    (roots : Set (Call R g os B)) (xs : List (Action (Call R g os B) (Address R g os B)))
    (h : Causal nextCall (roots,∅) xs)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ c o,Action.read c o∈xs → o.1=c)
    (hCap : ∀ c o,Action.invoke c o∈xs → c.history.back.length<B)
    (w : List (OfferType os)) (hw : w≠[])
    (hNo : ∀ d p,Action.read d p∈xs→addressGateWord p≠w) :
    ∀ c o,Action.read c o∈xs→¬w<+:addressGateWord o := by
  intro c o ho hwO
  obtain ⟨d,p,hP,hW⟩ := full_history_prefix_was_read roots xs h hRoot hRead hCap c o ho w hw hwO
  exact hNo d p hP hW

def privateCallWord (ban : Finset Offer) (c : Call R g os B) : List (OfferType (trimOffers os ban)) :=
  (ordinaryPrivateTail ban c.history.back).reverse

theorem private_read_word_eq (ban : Finset Offer) (e : HostEdge g)
    (o : Address R g os B) (ho : o.2.val∉ban) :
    addressGateWord (logicalPrivateAddress ban e o ho)=privateCallWord ban o.1++[trimmedPresentType ban o.2 ho] :=
  rfl

def OldPrivateReadWord (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (xs : List (Action (Call R g os B) (Address R g os B))) (w : List (OfferType (trimOffers os ban))) : Prop :=
  ∃ c o,Action.read c o∈xs ∧ ∃ ho : o.2.val∉ban,
    logicalSeedPort seed ban o=some e ∧ addressGateWord (logicalPrivateAddress ban e o ho)=w

set_option maxHeartbeats 1800000 in
theorem private_history_prefix_was_read_in_same_attachment
    (seed : Finset Edge) (ban : Finset Offer)
    (roots : Set (Call R g os B)) (xs : List (Action (Call R g os B) (Address R g os B)))
    (h : Causal nextCall (roots,∅) xs)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ c o,Action.read c o∈xs → o.1=c)
    (hCap : ∀ c o,Action.invoke c o∈xs → c.history.back.length<B) :
    ∀ c o,Action.read c o∈xs → ∀ (ho : o.2.val∉ban) (e : HostEdge g),
      logicalSeedPort seed ban o=some e →
      ∀ w : List (OfferType (trimOffers os ban)),w≠[]→
        w<+:addressGateWord (logicalPrivateAddress ban e o ho)→OldPrivateReadWord seed ban e xs w := by
  classical
  let Good (c : Call R g os B) := ∀ (T : OfferType os) (e : HostEdge g),
    logicalSeedPort seed ban (c,T)=some e → ∀ w,w≠[]→w<+:privateCallWord ban c→
      OldPrivateReadWord seed ban e xs w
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
        refine ⟨c,o,hSeen,hT,hPort,?_⟩
        rw [private_read_word_eq,hEq]
        exact (hW.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm
  have hGood := (h.good_callers hStart hStep).1
  intro c o hO ho e hPort w hw hW
  have hEq := hRead c o hO
  rw [private_read_word_eq,hEq] at hW
  by_cases hShort : w.length≤(privateCallWord ban c).length
  · have hC : (c,o.2)=o := Prod.ext hEq.symm rfl
    exact hGood c o hO o.2 e (hC.symm ▸ hPort) w hw ((List.isPrefix_append_of_length hShort).mp hW)
  · have hL := hW.length_le
    simp only [List.length_append,List.length_singleton] at hL
    refine ⟨c,o,hO,ho,hPort,?_⟩
    rw [private_read_word_eq,hEq]
    exact (hW.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm

end
end JSP960.TrueFourCycle

