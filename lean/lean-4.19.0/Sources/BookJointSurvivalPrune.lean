module

public import BookJointSurvivalRepairMarks
@[expose] public section

/-! A static deletion of candidate types can be replayed without the old
transcript as an oracle, provided it deletes no actually invoked child.
Eager candidate reads need not all remain. -/

namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
variable {O C V : Type*} [LinearOrder V]

def retainAction (keep : C → O → Bool) : Action C O → Bool
  | .read c o => keep c o
  | .invoke _ _ => true

private theorem sorted_perm_eq_on {A : Type*}
    (R : A → A → Prop) {xs ys : List A} (hp : xs.Perm ys)
    (hx : xs.Pairwise R) (hy : ys.Pairwise R)
    (ha : ∀ a ∈ xs, ∀ b ∈ xs, R a b → R b a → a = b) : xs = ys := by
  classical
  induction xs generalizing ys with
  | nil => exact List.perm_nil.mp hp.symm |>.symm
  | cons a xs ih =>
    cases ys with
    | nil =>
      have hm : a ∈ ([] : List A) := hp.mem_iff.mp List.mem_cons_self
      exact (List.not_mem_nil hm).elim
    | cons b ys =>
      have hEq : a = b := by
        by_cases hh : a = b
        · exact hh
        have hB : b ∈ a::xs := hp.mem_iff.mpr List.mem_cons_self
        have hA : a ∈ b::ys := hp.mem_iff.mp List.mem_cons_self
        have hB' := (List.mem_cons.mp hB).resolve_left (Ne.symm hh)
        have hA' := (List.mem_cons.mp hA).resolve_left hh
        exact False.elim (hh (ha a List.mem_cons_self b hB ((List.pairwise_cons.mp hx).1 _ hB')
          ((List.pairwise_cons.mp hy).1 _ hA')))
      subst b
      have ht := ih hp.cons_inv (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
        (fun a ha' b hb' => ha a (List.mem_cons_of_mem _ ha') b (List.mem_cons_of_mem _ hb'))
      rw [ht]

theorem ordered_filter_of_local_inj (get : O → V) (os : List O) (keep : O → Bool)
    (hinj : ∀ a ∈ os, ∀ b ∈ os, get a = get b → a = b) :
    ordered get (os.filter keep) = (ordered get os).filter (fun p => keep p.1) := by
  let key : (O×V) → (O×V) → Prop := fun a b => a.2 ≤ b.2
  have order (W : List O) : (ordered get W).Pairwise key := by
    have hTrans : ∀ a b c : O×V, decide (a.2 ≤ b.2) → decide (b.2 ≤ c.2) →
        decide (a.2 ≤ c.2) := by
      simp only [decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have hTot : ∀ a b : O×V, (decide (a.2 ≤ b.2) || decide (b.2 ≤ a.2)) = true := by
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total ..
    simpa [ordered,key] using (List.pairwise_mergeSort hTrans hTot (W.map fun o => (o,get o)))
  have perm (W : List O) : (ordered get W).Perm (W.map fun o => (o,get o)) :=
    List.mergeSort_perm _ _
  have hf : (os.filter keep).map (fun o => (o,get o)) =
      (os.map fun o => (o,get o)).filter (fun p => keep p.1) := by
    induction os with
    | nil => rfl
    | cons a os ih =>
      cases he : keep a <;> simp [he,ih (fun x hx y hy => hinj x
        (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
  apply sorted_perm_eq_on key
  · apply (perm _).trans
    rw [hf]
    exact (List.Perm.filter _ (perm os)).symm
  · exact order _
  · exact (order os).filter _
  · intro a ha b hb hab hba
    have ma := (perm _).mem_iff.mp ha
    have mb := (perm _).mem_iff.mp hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mb
    have he := hinj x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy)
      (le_antisymm hab hba)
    subst y
    rfl

theorem timedBatch_prune_of_keep_invoked
    (keep : C → O → Bool) (c : C) (t : V) (xs : List (O × V))
    (full child : O → V → List (Action C O) × Bool)
    (hkeep : ∀ d o, Action.invoke d o ∈ (timedBatch full c t xs).1 → keep d o = true)
    (hchild : ∀ p ∈ xs, (∀ d o, Action.invoke d o ∈ (full p.1 p.2).1 → keep d o = true) →
      child p.1 p.2 = ((full p.1 p.2).1.filter (retainAction keep),(full p.1 p.2).2)) :
    timedBatch child c t (xs.filter fun p => keep c p.1) =
      ((timedBatch full c t xs).1.filter (retainAction keep),(timedBatch full c t xs).2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨o,v⟩
    have hh := fun p hp => hchild p (List.mem_cons_of_mem _ hp)
    by_cases hv : v < t
    · have he : Action.invoke c o ∈ (timedBatch full c t ((o,v)::xs)).1 := by
        cases h : (full o v).2 <;> simp [timedBatch,hv,h]
      have hk := hkeep c o he
      have hAll : ∀ d z, Action.invoke d z ∈ (full o v).1 → keep d z = true := by
        intro d z hz
        apply hkeep d z
        cases hc : (full o v).2 <;> simp [timedBatch,hv,hc,hz]
      have hSame := hchild (o,v) (by simp) hAll
      change child o v = ((full o v).1.filter (retainAction keep),(full o v).2) at hSame
      cases hc : (full o v).2
      · have hr := ih (fun d z hz => hkeep d z (by simp [timedBatch,hv,hc,hz])) hh
        simp [timedBatch,hv,hk,hc,hSame,hr,List.filter_cons,retainAction]
      · simp [timedBatch,hv,hk,hc,hSame,List.filter_cons,retainAction]
    · have hs : ∀ d z, Action.invoke d z ∈ (timedBatch full c t xs).1 → keep d z = true := by
        intro d z hz
        exact hkeep d z (by simpa [timedBatch,hv] using hz)
      cases hk : keep c o <;> simpa [timedBatch,hv,hk] using ih hs hh

/-- Once a static kept catalog is specified, no undisclosed chronological
answer is used to run it. If the full chronological execution never
invoked a removed entry, all genuine invocations and the survival result
are unchanged and the read trace is precisely the retained sublist. -/
theorem timed_prune_of_keep_invoked
    (get : O → V) (catalog : C → List O) (next : O → C)
    (keep : C → O → Bool)
    (hinj : ∀ c a, a ∈ catalog c → ∀ b ∈ catalog c, get a = get b → a = b)
    (fuel : ℕ) (c : C) (t : V)
    (hKeep : ∀ d o, Action.invoke d o ∈ (timed get catalog next fuel c t).1 → keep d o = true) :
    timed get (fun d => (catalog d).filter (keep d)) next fuel c t =
      ((timed get catalog next fuel c t).1.filter (retainAction keep),
        (timed get catalog next fuel c t).2) := by
  induction fuel generalizing c t with
  | zero => rfl
  | succ j ih =>
    let full := fun o v => timed get catalog next j (next o) v
    let child := fun o v => timed get (fun d => (catalog d).filter (keep d)) next j (next o) v
    have he := timedBatch_prune_of_keep_invoked keep c t (ordered get (catalog c)) full child
      (fun d o h => hKeep d o (List.mem_append_right _ h))
      (fun p _ h => ih (next p.1) p.2 h)
    have hf : ((catalog c).filter (keep c)).map (Action.read c) =
        ((catalog c).map (Action.read c)).filter (retainAction keep) := by
      generalize catalog c = xs
      induction xs with
      | nil => rfl
      | cons o xs ih => cases h : keep c o <;> simp [h,retainAction,ih]
    simp only [timed,List.filter_append]
    rw [ordered_filter_of_local_inj get _ _ (hinj c),hf]
    exact congrArg (fun p : List (Action C O) × Bool =>
      (((catalog c).map (Action.read c)).filter (retainAction keep) ++ p.1,p.2)) he

end JSP960.BookJointSurvival.Timeline
