module

public import ERPortCost
public import ERPortReveal
@[expose] public section

/-! Explore from a public port. Only the crossed pairs are exposed,
so the history is invariant under every permutation of the other
ports. A walk hitting an already exposed port is charged at once. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {m : ℕ} {A : Type} (q : Probe.Law (Shuffle m)) (tag : Slots m → A)
    (rev : A → A) (sib : Slots m → Finset (Slots m))
    (ok : Slots m → Slots m → Prop) (h : ℕ)

def reach (e : Shuffle m) : ℕ → Slots m → Prop
  | 0, _ => True
  | r+1, x => old h e x ∧ ok x (partner e x) ∧
      ∃ u ∈ sib (partner e x), reach e r u

def bill (D r h : ℕ) : ℝ := ((2*r:ℝ)+1) * ((D:ℝ)+1) + 2*h

theorem bill_nn (D r h : ℕ) : 0 ≤ bill D r h := by unfold bill; positivity

variable {D R : ℕ} (deg : capacity sib D) (loop : ∀ x, x ∉ sib x)
    (sym : Symmetric q tag) (matched : Matched q tag rev h)

def touch (B : Finset (Slots m)) (x : Slots m) (u : Slots m) : ℝ :=
  if u ∈ insert x B then 1 else 0

theorem touch_nn (B : Finset (Slots m)) (x u : Slots m) : 0 ≤ touch B x u := by
  unfold touch
  split <;> norm_num

include deg in
theorem touch_sum (B : Finset (Slots m)) (x : Slots m) (T : Finset (Slots m)) :
    (∑ y ∈ T, value sib ok (touch B x) x y) ≤ D * ((B.card:ℝ)+1) := by
  refine le_trans ?_ ((deg _ (touch_nn B x)).trans ?_)
  · refine (sum_le_sum (g:=fun y => ∑ u ∈ sib y, touch B x u) (fun y _ => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ =>
        sum_nonneg fun u _ => touch_nn B x u))
    unfold value
    split
    · exact le_rfl
    exact sum_nonneg fun u _ => touch_nn B x u
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold touch
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_insert_le x B

include deg loop sym matched in
theorem reach_bound (r : ℕ) {E : Shuffle m → Prop} {B : Finset (Slots m)}
    (free : Free E B) (size : B.card + 2*r ≤ 2*R)
    {x : Slots m} (fresh : x ∉ B) :
    prob q (fun e => E e ∧ reach sib ok h e r x) ≤
      prob q E * power tag rev sib ok (bill D R h) r x := by
  induction r generalizing E B x with
  | zero =>
    rw [power,mul_one]
    exact prob_mono q fun _ _ hE => hE.1
  | succ r ih =>
    let f := power tag rev sib ok (bill D R h) r
    let g := fun u => f u + touch B x u
    have nf (u) : 0 ≤ f u := power_nonneg _ _ _ _ (bill_nn D R h) r u
    have ng (u) : 0 ≤ g u := add_nonneg (nf u) (touch_nn _ _ _)
    have pay (y : Slots m) :
        prob q (fun e => (E e ∧ reach sib ok h e (r+1) x) ∧ partner e x = y) ≤
          prob q (pin E x y) * value sib ok g x y := by
      by_cases good : ok x y
      · rw [value,ite_eq_left good,mul_sum]
        refine (prob_union q _ (sib y) (fun u e => pin E x y e ∧ reach sib ok h e r u)
          (fun e _ w => ?_)).trans (sum_le_sum fun u hu => ?_)
        · obtain ⟨⟨he,_,_,u,hu,hr⟩,hp⟩ := w
          exact ⟨u,hp ▸ hu,⟨he,hp⟩,hr⟩
        by_cases hit : u ∈ insert x B
        · have one : 1 ≤ g u := by
            unfold g touch
            rw [ite_eq_left hit]
            exact le_add_of_nonneg_left (nf u)
          exact (prob_mono q (F:=pin E x y) (fun _ _ a => a.1)).trans
            (le_mul_of_one_le_right (prob_nonneg _ _) one)
        have ne : u ≠ y := by rintro rfl; exact loop _ hu
        have fresh' : u ∉ insert x (insert y B) := by
          simp only [mem_insert,not_or] at hit ⊢
          exact ⟨hit.1,ne,hit.2⟩
        have size' : (insert x (insert y B)).card + 2*r ≤ 2*R := by
          have := card_insert_le x (insert y B)
          have := card_insert_le y B
          omega
        exact (ih (free.pin x y) size' fresh').trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (touch_nn B x u)) (prob_nonneg _ _))
      rw [value,ite_eq_right good,mul_zero]
      have empty : ∀ e, ¬ ((E e ∧ reach sib ok h e (r+1) x) ∧ partner e x = y) := by
        rintro e ⟨⟨_,_,a,_⟩,hp⟩
        exact good (hp ▸ a)
      simp [prob,empty]
    rw [power,step,← mul_div_assoc,le_div_iff₀ (pool_pos tag x),mul_comm]
    refine (reveal q tag rev h sym matched free fresh _ (fun _ w => ⟨w.1,w.2.1⟩)
      (value sib ok g x) (value_nonneg _ _ ng x) (fun y _ => pay y)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _)
    unfold g
    simp only [value_add,sum_add_distrib]
    have b := touch_sum sib ok deg B x (pool tag (rev (tag x)))
    have c : (B.card:ℝ) ≤ 2*R := by exact_mod_cast (show B.card ≤ 2*R by omega)
    unfold bill
    change _ ≤ _ + ∑ y ∈ pool tag (rev (tag x)), value sib ok f x y
    linarith only [b,c,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg D)]

include deg loop sym matched in
theorem reach_sum [Fintype A] (hr : Function.Involutive rev) (r : ℕ) :
    (∑ x, prob q (fun e => reach sib ok h e r x)) ≤
      (∑ x, power tag rev sib ok 0 r x) +
        (Fintype.card A:ℝ) * bill D r h * growth D r := by
  refine le_trans ?_ (power_sum tag rev sib ok hr deg (bill_nn D r h) r)
  apply sum_le_sum
  intro x _
  have f : Free (fun _ : Shuffle m => True) ∅ := by simp [Free]
  have z := reach_bound q tag rev sib ok h deg loop sym matched (R:=r)
    r f (by simp) (x:=x) (by simp)
  simpa only [true_and,show prob q (fun _ => True) = 1 by simp [prob],one_mul] using z

#print axioms reach_sum
end Response.ERLower.PortPool
