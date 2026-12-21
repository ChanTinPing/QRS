module

public import ERPortSwap
@[expose] public section

/-! A one-step estimate on the public alphabet. Using the source
multiplicity in the denominator permits summation without inverse
powers of small masses. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {m : ℕ} {A : Type} (q : Probe.Law (Shuffle m)) (tag : Slots m → A)
    (rev : A → A) (h : ℕ)

def Matched := ∀ e, q.w e ≠ 0 → ∀ x, old h e x → tag (partner e x) = rev (tag x)

theorem hole_count (e : Shuffle m) : (univ.filter fun x => ¬old h e x).card ≤ 2*h := by
  let f : Slots m → ℕ := fun x => if ¬old h e x then 1 else 0
  have eq : (univ.filter fun x => ¬old h e x).card = ∑ x, f x := card_filter _ _
  rw [eq,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [f,old,symm_apply_apply,Finset.sum_const,card_univ,
    Fintype.card_bool,smul_eq_mul,← mul_sum,← card_filter]
  have sub : (univ.filter fun j : Fin m => ¬ j.val < m-h) ⊆
      (univ.filter fun j : Fin m => m-h ≤ j.val) := by simp
  have hc : (univ.filter fun j : Fin m => m-h ≤ j.val).card ≤ h := by
    let idx (j : Fin m) := j.val - (m-h)
    refine card_le_card_of_injOn idx (t:=range h) ?_ ?_ |>.trans_eq (card_range h)
    · intro j hj
      rw [mem_coe,mem_range]
      unfold idx
      have := (mem_filter.mp hj).2
      omega
    · intro a ha b hb eq
      unfold idx at eq
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      exact Fin.ext (by omega)
  exact Nat.mul_le_mul_left 2 ((card_le_card sub).trans hc)

theorem balance (matched : Matched q tag rev h) (a : A) :
    (pool tag a).card ≤ (pool tag (rev a)).card + 2*h := by
  obtain ⟨e,he⟩ : ∃ e, q.w e ≠ 0 := by
    by_contra! hz
    have := q.total
    simp [hz] at this
  have bound : ((pool tag a).filter (old h e)).card ≤ (pool tag (rev a)).card := by
    apply card_le_card_of_injOn (partner e)
    · intro x hx
      obtain ⟨ha,hx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(matched e he x hx).trans (congrArg rev (mem_filter.mp ha).2)⟩
    exact (Function.Involutive.injective (partner_inv e)).injOn
  have sub := filter_subset_filter (fun x => ¬old h e x) (subset_univ (pool tag a))
  have b := add_le_add bound ((card_le_card sub).trans (hole_count h e))
  rwa [card_filter_add_card_filter_not] at b

theorem reveal (sym : Symmetric q tag) (matched : Matched q tag rev h)
    {E : Shuffle m → Prop} {B : Finset (Slots m)} (free : Free E B)
    {x : Slots m} (fresh : x ∉ B) (F : Shuffle m → Prop)
    (hit : ∀ e, F e → E e ∧ old h e x)
    (f : Slots m → ℝ) (nn : ∀ y, 0 ≤ f y)
    (pay : ∀ y ∈ targets tag B x (rev (tag x)),
      prob q (fun e => F e ∧ partner e x = y) ≤ prob q (pin E x y) * f y) :
    ((pool tag (tag x)).card:ℝ) * prob q F ≤ prob q E *
      ((B.card:ℝ) + 1 + 2*h + ∑ y ∈ pool tag (rev (tag x)), f y) := by
  let T := targets tag B x (rev (tag x))
  have total : prob q F ≤ ∑ y ∈ T, prob q (fun e => F e ∧ partner e x = y) := by
    apply prob_union
    intro e he hf
    obtain ⟨hE,ho⟩ := hit e hf
    refine ⟨partner e x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,matched e he x ho⟩,?_⟩,hf,rfl⟩
    rw [mem_insert]
    rintro (eq|inB)
    · exact partner_ne _ _ eq
    exact fresh ((partner_inv e x) ▸ free.2 e hE _ inB)
  have first : (T.card:ℝ) * prob q F ≤ prob q E * ∑ y ∈ pool tag (rev (tag x)), f y := by
    refine (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)).trans ?_
    have sub : T ⊆ pool tag (rev (tag x)) := sdiff_subset
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nn y)) (prob_nonneg _ _))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun y hy => (mul_le_mul_of_nonneg_left (pay y hy)
      (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pin_bound q tag sym free hy) (nn y)
  have bound : (pool tag (tag x)).card ≤ B.card + 1 + 2*h + T.card := by
    have h1 := balance q tag rev h matched (tag x)
    have h2 := card_le_card_sdiff_add_card (s:=pool tag (rev (tag x))) (t:=insert x B)
    have h3 := card_insert_le x B
    unfold T targets
    omega
  have b : ((pool tag (tag x)).card:ℝ) ≤ (B.card:ℝ) + 1 + 2*h + T.card := by exact_mod_cast bound
  refine (mul_le_mul_of_nonneg_right b (prob_nonneg _ _)).trans ?_
  rw [add_mul,mul_add,mul_comm _ (prob q F)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (prob_mono q fun e _ hx => (hit e hx).1) (by positivity)) first

#print axioms reveal
end Response.ERLower.PortPool
