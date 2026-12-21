module

public import BookJointSurvivalCommonFuel
@[expose] public section

/-! The shared-clock execution depends only on the physical focus
catalogue, not on the reset occurrence ID or saved ancestry. Under
distinct physical clocks, its Boolean and multiset of physical reads
are unchanged by choosing another enumeration of the same catalogue. -/

namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
open scoped List
variable {O₁ O₂ C₁ C₂ K V : Type*} [LinearOrder V]

theorem ordered_mem_value {O : Type*} (get : O → V) (xs : List O) (p : O×V)
    (hp : p ∈ ordered get xs) : p.2 = get p.1 := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hp)
  rfl

theorem ordered_kind_map {O : Type*} (prio : K → V) (kind : O → K) (xs : List O) :
    (ordered (prio ∘ kind) xs).map (fun p => kind p.1) =
      (xs.map kind).mergeSort (fun a b => decide (prio a ≤ prio b)) := by
  have h1 := List.map_mergeSort (l := xs) (f := fun o => (o,(prio ∘ kind) o))
    (r := fun a b => decide ((prio ∘ kind) a ≤ (prio ∘ kind) b))
    (s := fun a b => decide (a.2 ≤ b.2)) (fun _ _ _ _ => rfl)
  have h2 := List.map_mergeSort (l := xs) (f := kind)
    (r := fun a b => decide ((prio ∘ kind) a ≤ (prio ∘ kind) b))
    (s := fun a b => decide (prio a ≤ prio b)) (fun _ _ _ _ => rfl)
  unfold ordered
  rw [← h1,List.map_map]
  exact h2

theorem ordered_kind_eq (prio : K → V) (hk : Function.Injective prio)
    (kind₁ : O₁ → K) (kind₂ : O₂ → K) (xs : List O₁) (ys : List O₂)
    (hp : (xs.map kind₁).Perm (ys.map kind₂)) :
    (ordered (prio ∘ kind₁) xs).map (fun p => kind₁ p.1) =
      (ordered (prio ∘ kind₂) ys).map (fun p => kind₂ p.1) := by
  rw [ordered_kind_map,ordered_kind_map]
  let R := fun a b : K => prio a ≤ prio b

  have hTr : ∀ a b c : K, decide (prio a ≤ prio b) → decide (prio b ≤ prio c) →
      decide (prio a ≤ prio c) := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hTot : ∀ a b : K, (decide (prio a ≤ prio b) || decide (prio b ≤ prio a)) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total ..
  apply List.Perm.eq_of_pairwise (le := R)
  · exact fun _ _ _ _ a b => hk (le_antisymm a b)

  · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort hTr hTot (xs.map kind₁)
  · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort hTr hTot (ys.map kind₂)
  · exact (List.mergeSort_perm _ _).trans (hp.trans (List.mergeSort_perm _ _).symm)

def physResult {O C : Type*} (kind : O → K) (run : List (Action C O) × Bool) : List K × Bool :=
  ((reads run.1).map kind,run.2)

theorem timedBatch_phys_congr {O₁ O₂ C₁ C₂ K V : Type*} [LinearOrder V]
    (p : K → V) (k : O₁ → K) (l : O₂ → K) (c : C₁) (d : C₂) (t : V)
    (A : O₁ → V → List (Action C₁ O₁) × Bool) (B : O₂ → V → List (Action C₂ O₂) × Bool)
    (xs : List (O₁×V)) (ys : List (O₂×V))
    (hK : xs.map (fun q => k q.1) = ys.map (fun q => l q.1))
    (hX : ∀ q ∈ xs, q.2 = p (k q.1)) (hY : ∀ q ∈ ys, q.2 = p (l q.1))
    (hChild : ∀ a ∈ xs, ∀ b ∈ ys, k a.1 = l b.1 →
      (physResult k (A a.1 a.2)).1.Perm (physResult l (B b.1 b.2)).1 ∧
      (A a.1 a.2).2 = (B b.1 b.2).2) :
    (physResult k (timedBatch A c t xs)).1.Perm (physResult l (timedBatch B d t ys)).1 ∧
      (timedBatch A c t xs).2 = (timedBatch B d t ys).2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨List.Perm.refl _,rfl⟩
    | cons q ys => simp at hK
  | cons q xs ih =>
    cases ys with
    | nil => simp at hK
    | cons r ys =>
      rcases q with ⟨a,v⟩
      rcases r with ⟨b,w⟩
      obtain ⟨he,htail⟩ := List.cons.inj hK
      have hyp := hChild (a,v) List.mem_cons_self (b,w) List.mem_cons_self he
      have hvw : v = w := (hX (a,v) List.mem_cons_self).trans
        ((congrArg p he).trans (hY (b,w) List.mem_cons_self).symm)
      subst w
      have hr := ih ys htail
        (fun q hq => hX q (List.mem_cons_of_mem _ hq))
        (fun q hq => hY q (List.mem_cons_of_mem _ hq))
        (fun q hq r hr => hChild q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))
      by_cases h : v < t
      · cases hc : (A a v).2
        · have hd : (B b v).2 = false := hyp.2.symm.trans hc
          have hv := hyp.1.append hr.1
          exact ⟨by simpa only [physResult,timedBatch,h,ite_true,hc,hd,Bool.false_eq_true,ite_false,
            reads_invoke,reads_append,List.map_append] using hv,
            by simpa only [timedBatch,h,ite_true,hc,hd,Bool.false_eq_true,ite_false] using hr.2⟩
        · have hd : (B b v).2 = true := hyp.2.symm.trans hc
          exact ⟨by simpa only [physResult,timedBatch,h,ite_true,hc,hd,reads_invoke] using hyp.1,
            by simp only [timedBatch,h,ite_true,hc,hd]⟩
      · simpa only [timedBatch,h,ite_false] using hr

theorem timed_physical_relabel
    (prio : K → V) (hPrio : Function.Injective prio) (k : O₁ → K) (l : O₂ → K)
    (cat₁ : C₁ → List O₁) (cat₂ : C₂ → List O₂)
    (next₁ : O₁ → C₁) (next₂ : O₂ → C₂) (Match : C₁ → C₂ → Prop)
    (hCat : ∀ c d, Match c d → ((cat₁ c).map k).Perm ((cat₂ d).map l))
    (hNext : ∀ c d, Match c d → ∀ a ∈ cat₁ c, ∀ b ∈ cat₂ d, k a = l b → Match (next₁ a) (next₂ b))
    (fuel : ℕ) (c : C₁) (d : C₂) (hMatch : Match c d) (t : V) :
    (physResult k (timed (prio ∘ k) cat₁ next₁ fuel c t)).1.Perm
      (physResult l (timed (prio ∘ l) cat₂ next₂ fuel d t)).1 ∧
    (timed (prio ∘ k) cat₁ next₁ fuel c t).2 =
      (timed (prio ∘ l) cat₂ next₂ fuel d t).2 := by
  induction fuel generalizing c d t with
  | zero => exact ⟨List.Perm.refl _,rfl⟩
  | succ j ih =>
    let xs := ordered (prio ∘ k) (cat₁ c)
    let ys := ordered (prio ∘ l) (cat₂ d)
    let A := fun o v => timed (prio ∘ k) cat₁ next₁ j (next₁ o) v
    let B := fun o v => timed (prio ∘ l) cat₂ next₂ j (next₂ o) v
    have hx (a : O₁×V) (ha : a ∈ xs) : a.2 = prio (k a.1) := ordered_mem_value _ _ _ ha
    have hy (b : O₂×V) (hb : b ∈ ys) : b.2 = prio (l b.1) := ordered_mem_value _ _ _ hb
    have hEq := ordered_kind_eq prio hPrio k l (cat₁ c) (cat₂ d) (hCat c d hMatch)
    have hSub : ∀ a ∈ xs, ∀ b ∈ ys, k a.1 = l b.1 →
      (physResult k (A a.1 a.2)).1.Perm (physResult l (B b.1 b.2)).1 ∧
      (A a.1 a.2).2 = (B b.1 b.2).2 := by
        intro a ha b hb h
        have hM := hNext c d hMatch a.1 (fst_mem_of_ordered ha) b.1 (fst_mem_of_ordered hb) h
        have he : a.2 = b.2 := (hx a ha).trans ((congrArg prio h).trans (hy b hb).symm)
        rw [← he]
        exact ih (next₁ a.1) (next₂ b.1) hM a.2
    have h := timedBatch_phys_congr prio k l c d t A B xs ys hEq hx hy hSub
    refine ⟨?_,h.2⟩
    have hp := (hCat c d hMatch).append h.1
    simpa only [physResult,timed,reads_append,reads_readsMap,List.map_append] using hp

end JSP960.BookJointSurvival.Timeline
