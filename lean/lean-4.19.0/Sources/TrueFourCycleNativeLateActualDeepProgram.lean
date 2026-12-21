module

public import TrueFourCycleNativeLateFixedDeepLayout
public import TrueFourCycleNativeLateActualMatchedChart
@[expose] public section

/-! A full-left deep routed arm provides exactly the fixed
bank's layout, all literal supported calls and the actual
decreasing pin order. No averaging over a selector is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.CompetitionCones
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem next_stem_eq_gate_if_paid_with_positive_fuel
    {R : Type*} {a : Address R g os B} {q : ℕ}
    (hP : 0<q) (hRoom : (nextCall a).history.back.length+q≤B) :
    callStem (nextCall a)=addressGateWord a := by
  apply callStem_nextCall _ _ rfl
  have hSmall : (nextCall a).history.back.length<B := by omega
  have hLen := a.1.history.bounded
  by_contra hh
  have h := Nat.le_of_not_gt hh
  change ((a.2 :: a.1.history.back).take B).length<B at hSmall
  rw [List.length_take, List.length_cons, min_eq_left (by omega)] at hSmall
  exact (lt_irrefl B) hSmall

set_option maxHeartbeats 8500000 in
theorem actual_full_deep_prices_admit_fixed_unread_bank
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hQ : q≤B) (hP : 0<q) (r : Call Root g os B) (hr : supportedFocus r) (s : ℝ)
    (x : ScopeKeys g os B ban Bool→ℝ) (hX : Function.Injective x)
    (Z : ScopedActiveRoute ban x (.inr (e,p)) q r s)
    (hSelector : ∀ v,v≠(.inr (e,p) : EffectiveScopedBase g os B ban)→Z.sx v=false)
    (l : ℕ) :
    let w := addressGateWord p
    let W := routedPrivateMembers ban Z.path
    (∀ i : Fin W.length,l < i.val → W[i.val].2≠p →
      let a := W[i.val].2
      let c := attachCallTag e (nextCall a)
      let v := w.take (l+1)
      (e,v)∈latePrivateEntrance e p l ∧
      v<+:word (attachAddressTag e a) ∧ v<+:callStem c ∧
      c.history.back.length+q≤B ∧ callStem c<+:w ∧
      privateRowPass (retainedSideCatalog {w} c) q (x (.inr (e,a),Z.sx (.inr (e,a))))
        (fun u=>x (taggedAttachmentScopeEmbedding ban
          (u,Z.sx (.inr (u.1.root,unitAddressOfTagged u)))))) →
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let pF (i : K) : ScopeKeys g os B ban Bool := (.inr (e,a i),false)
    (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
      (nextCall (a i)).history.back.length+q≤B) ∧
    (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
      callStem (nextCall (a i))<+:w ∧
      w.take (l+1)<+:addressGateWord (a i) ∧
      w.take (l+1)<+:callStem (nextCall (a i)) ∧
      (e,w.take (l+1))∈latePrivateEntrance e p l ∧
      addressGateWord (a i)<+:w) ∧
    (∀ i : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a i)))) q
      (x (pF i)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) ∧
    Function.Injective pF ∧
    ∀ i j : K,i.val.val<j.val.val→x (pF j)<x (pF i) := by
  intro w W hPay K a pF
  obtain ⟨hAll,hInj,hClock⟩ :=
    actual_full_leg_has_fixed_deep_private_rows hw ban e p q hQ r hr s x hX Z hSelector l hPay
  refine ⟨?_,?_,fun j=>(hAll j).2.2.2.2.2.2.2.2,hInj,hClock⟩
  · intro j
    exact ⟨(hAll j).1,(hAll j).2.1,(hAll j).2.2.2.2.2.2.1⟩
  · intro j
    obtain ⟨_,_,hLen,hEnt,hPrefix,hStem,hRoom,hPfx,_⟩ := hAll j
    have hEq := next_stem_eq_gate_if_paid_with_positive_fuel (a:=a j) hP hRoom
    exact ⟨hLen,hPfx,hPrefix,hStem,hEnt,hEq ▸ hPfx⟩

end
end JSP960.TrueFourCycle
