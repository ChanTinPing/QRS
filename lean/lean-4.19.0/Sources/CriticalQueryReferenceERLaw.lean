module

public import CriticalQueryReferenceVetoDependency
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def allPresent (S : Finset E) (w : E→Bool) : Prop := ∀ e∈S,w e=true

theorem eventProb_bit_split (S : Finset E) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (A : ((↥S)→Bool)→Prop) (B : ({e // e∉S}→Bool)→Prop) :
    let F := split (fun e => e∈S)
    let p := bitField (E:=E) q hp hq
    let p₀ := bitField (E:=↥S) q hp hq
    let p₁ := bitField (E:={e // e∉S}) q hp hq
    eventProb p (fun w => A (F w).1 ∧ B (F w).2)=eventProb p₀ A*eventProb p₁ B := by
  classical
  dsimp only
  let F := split (fun e => e∈S)
  let p := bitField (E:=E) q hp hq
  let p₀ := bitField (E:=↥S) q hp hq
  let p₁ := bitField (E:={e // e∉S}) q hp hq
  change eventProb p (fun w => A (F w).1 ∧ B (F w).2)=eventProb p₀ A*eventProb p₁ B
  let W (z : ((↥S)→Bool)×({e // e∉S}→Bool)) : ℝ :=
    (if A z.1 then p₀.mass z.1 else 0)*(if B z.2 then p₁.mass z.2 else 0)
  have H : eventProb p (fun w => A (F w).1 ∧ B (F w).2)=∑ z,W z := by
    unfold eventProb
    apply Fintype.sum_equiv F
    intro w
    have he : p.mass w=p₀.mass (F w).1*p₁.mass (F w).2 := by
      let e := Equiv.sumCompl (fun x => x∈S)
      have H' := Fintype.prod_equiv e (fun z => bernWeight q (w (e z)))
        (fun z => bernWeight q (w z)) (fun _ => rfl)
      rw [Fintype.prod_sum_type] at H'
      simp only [e,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr] at H'
      simpa only [p,p₀,p₁,bitField,F,split] using H'.symm
    unfold W
    rw [he]
    by_cases ha : A (F w).1 <;> by_cases hb : B (F w).2 <;> simp [ha,hb]
  rw [H,Fintype.sum_prod_type]
  unfold eventProb W
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]

omit [DecidableEq E] in
theorem eventProb_true (p : FiniteLaw E) : eventProb p (fun _ => True)=1 := by
  simp [eventProb,p.total]

theorem eventProb_bit_restrict (S : Finset E) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (A : ((↥S)→Bool)→Prop) :
    eventProb (bitField (E:=E) q hp hq) (fun w => A (fun e => w e.val))=
      eventProb (bitField (E:=↥S) q hp hq) A := by
  have H := eventProb_bit_split S q hp hq A (fun _ => True)
  dsimp only at H
  rw [eventProb_true,mul_one] at H
  have He : (fun w : E→Bool => A ((split (fun e => e∈S) w).1) ∧ True)=
      (fun w : E→Bool => A (fun e => w e.val)) := by
    funext w
    apply propext
    exact ⟨And.left,fun h => ⟨h,trivial⟩⟩
  rwa [He] at H

theorem eventProb_all_present (S : Finset E) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField q hp hq) (allPresent S) = q^S.card := by
  classical
  let t : S→Bool := fun _ => true
  have E1 : allPresent S=(fun w : E→Bool => (fun e : ↥S => w e.val)=t) := by
    funext w
    apply propext
    exact ⟨fun h => funext (fun e => h e.val e.prop),
      fun h e he => congrFun h ⟨e,he⟩⟩
  rw [E1, eventProb_bit_restrict S q hp hq (fun v => v=t)]
  unfold eventProb
  rw [Finset.sum_eq_single t]
  · rw [if_pos rfl]
    simp [bitField,t,bernWeight]
  · intro v _ hv
    exact if_neg hv
  · simp

omit [Fintype E] in
theorem allPresent_and (S U : Finset E) :
    (fun w => allPresent S w∧allPresent U w)=allPresent (S∪U) := by
  funext w
  apply propext
  constructor
  · intro h e he
    exact (mem_union.mp he).elim (h.1 e) (h.2 e)
  · intro h
    exact ⟨fun e he => h e (mem_union_left _ he),fun e he => h e (mem_union_right _ he)⟩

theorem eventProb_disjoint_edge_families {I : Type*} [DecidableEq I]
    (F : I→Finset E) (i : I) (S : Finset I) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (hS : ∀ j∈S,Disjoint (F i) (F j)) :
    let p := bitField (E:=E) q hp hq
    eventProb p (fun w => allPresent (F i) w∧avoids (fun j => allPresent (F j)) S w) =
       eventProb p (allPresent (F i))*eventProb p (avoids (fun j => allPresent (F j)) S) := by
  classical
  let X := F i
  let A (x : X→Bool) := ∀ e,x e=true
  let B (y : {e // e∉X}→Bool) := ∀ j (hj : j∈S),
    ¬∀ e (he : e∈F j),y ⟨e,fun h => (Finset.disjoint_left.mp (hS j hj)) h he⟩=true
  let P := split (fun e => e∈X)
  let p := bitField (E:=E) q hp hq
  let p₀ := bitField (E:=↥X) q hp hq
  let p₁ := bitField (E:={e // e∉X}) q hp hq
  have ha : allPresent X=(fun w : E→Bool => A (P w).1) := by
    funext w
    apply propext
    exact ⟨fun h e => h e.val e.prop,fun h e he => h ⟨e,he⟩⟩
  have hb : avoids (fun j => allPresent (F j)) S=(fun w : E→Bool => B (P w).2) := rfl
  have hA : eventProb p (fun w => A (P w).1)=eventProb p₀ A :=
    eventProb_bit_restrict X q hp hq A
  have hB : eventProb p (fun w => B (P w).2)=eventProb p₁ B := by
    have H := eventProb_bit_split X q hp hq (fun _ => True) B
    dsimp only at H
    rw [eventProb_true,one_mul] at H
    have He : (fun w : E→Bool => True ∧ B ((split (fun e => e∈X) w).2)) =
        (fun w : E→Bool => B (P w).2) := by
      funext w
      apply propext
      exact ⟨And.right,fun h => ⟨trivial,h⟩⟩
    rw [He] at H
    exact H
  dsimp only
  change eventProb p (fun w => allPresent X w∧avoids (fun j => allPresent (F j)) S w)=_
  rw [ha,hb,hA,hB]
  exact eventProb_bit_split X q hp hq A B

end
end JSP960.CriticalQuery.Reference
