module

public import BookJointSurvivalStoppedNative
@[expose] public section

/-! At most one logical owner of each physical focus inside a forward
assay. This handles same-resource repeats, which distinct-focus type
geometry alone does not settle. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Causal.all_caller_sources {roots : Set C} {xs : List (Action C O)}
    (hc : Causal P.next (roots,∅) xs) :
    (∀ c o, Action.read c o ∈ xs → CallerSource P roots xs c) ∧
      (∀ c o, Action.invoke c o ∈ xs → CallerSource P roots xs c) := by
  apply hc.good_callers
  · exact ⟨fun c hc => Or.inl hc,by simp⟩
  · intro c o ho _
    exact Or.inr ⟨c,o,ho,rfl⟩

def ForwardEntering (T : ResourceForest Edge) (xs : List (Action C O)) : Prop :=
  ∀ c o, Action.invoke c o ∈ xs → ∀ e ∈ (P.data (P.next o)).focus,
    ∃ p ∈ (P.data c).focus, T.step p e

/-- The levels of the two genuine siblings of a paired root are equal.
Any forward continuation enters only resources of larger rank, so a
nonroot logical caller can never re-own an original root resource. -/
theorem forward_calls_strict_above_roots (T : ResourceForest Edge)
    (xs : List (Action C O)) (root : C) (hc : Causal P.next ({root},∅) xs)
    (hFor : ForwardEntering P T xs) (base : ℕ)
    (hBase : ∀ e ∈ (P.data root).focus, T.depth e = base) :
    ∀ c o, Action.invoke c o ∈ xs → ∀ e ∈ (P.data (P.next o)).focus, base < T.depth e := by
  let G : C → Prop := fun c => ∀ e ∈ (P.data c).focus, base ≤ T.depth e
  have hMove : ∀ c o, Action.invoke c o ∈ xs → G c →
      ∀ e ∈ (P.data (P.next o)).focus, base < T.depth e := by
    intro c o hO hC e hE
    obtain ⟨p,hp,hStep⟩ := hFor c o hO e hE
    exact (hC p hp).trans_lt (T.depth_strict e hStep.2.1 p hStep.2.2)
  have hg := hc.good_callers (G:=G)
    (⟨fun c h e he => by
       have hEq : c = root := h
       subst c
       exact (hBase e he).ge,
     by simp⟩ : ReadyGood G ({root},∅))
    (fun c o ho hG e he => (hMove c o ho hG e he).le)
  exact fun c o hO => hMove c o hO (hg.2 c o hO)

/-- Receipt for a single native paired assay (or untouched seed assay).
Forward ancestry, the first-birth type and catalog identity determine
each later logical caller from any one of its resources. -/
theorem forward_assay_same_focus_same_caller
    (T : ResourceForest Edge) (root : C) {xs : List (Action C O)}
    {seen : Finset ℕ} (hTran : Chronology P seen xs)
    (hc : Causal P.next ({root},∅) xs)
    (hFor : ForwardEntering P T xs) (base : ℕ)
    (hBase : ∀ e ∈ (P.data root).focus, T.depth e = base)
    (hCatalog : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p)
    (hTypes : ∀ c o d p, Action.invoke c o ∈ xs → Action.invoke d p ∈ xs →
      ∀ e ∈ (P.data (P.next o)).focus, e ∈ (P.data (P.next p)).focus → P.kind o = P.kind p) :
    ∀ e c d, CallerSource P {root} xs c → CallerSource P {root} xs d →
      e ∈ (P.data c).focus → e ∈ (P.data d).focus → c = d := by
  have hAbove := forward_calls_strict_above_roots P T xs root hc hFor base hBase
  have hCalls := hc.all_caller_sources P
  have hSlot (c : C) (o : O) (ho : Action.invoke c o ∈ xs) : o ∈ P.catalog c := by
    obtain ⟨u,v,he⟩ := List.append_of_mem ho
    exact ((he ▸ hTran : Chronology P seen (u++Action.invoke c o::v)).at_invoke P).1
  suffices H : ∀ k e, T.depth e = k → ∀ c d,
      CallerSource P {root} xs c → CallerSource P {root} xs d →
      e ∈ (P.data c).focus → e ∈ (P.data d).focus → c = d by
    intro e
    exact H (T.depth e) e rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro e he c d hC hD heC heD
    rcases hC with hC | ⟨u,o,ho,hu⟩ <;> rcases hD with hD | ⟨v,p,hp,hv⟩
    · exact (show c = root from hC).trans (show d = root from hD).symm
    · have hEq : c = root := hC
      subst c
      subst d
      exact ((hAbove v p hp e heD).ne (hBase e heC).symm).elim
    · have hEq : d = root := hD
      subst d
      subst c
      exact ((hAbove u o ho e heC).ne (hBase e heD).symm).elim
    · subst c
      subst d
      obtain ⟨x,hx,hStep⟩ := hFor u o ho e heC
      obtain ⟨y,hy,hStep'⟩ := hFor v p hp e heD
      have hEq : x = y := Option.some.inj (hStep.2.2.symm.trans hStep'.2.2)
      subst y
      have hLt := T.depth_strict e hStep.2.1 x hStep.2.2
      rw [he] at hLt
      have hPrev := ih (T.depth x) hLt x rfl u v (hCalls.2 u o ho) (hCalls.2 v p hp) hx hy
      have hType := hTypes u o v p ho hp e heC heD
      subst v
      exact congrArg P.next (hCatalog u o p (hSlot u o ho) (hSlot u p hp) hType)

end JSP960.BookJointSurvival.Timeline
