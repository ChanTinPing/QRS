module

public import Response.Regular.Bonferroni
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A : Type*} [DecidableEq A] [Fintype A]

def absent {d : ℕ} (S : Finset A) (x : Fin d → A) :=
  S \ Finset.univ.image x

def wordMass {d : ℕ} (p : A → ℝ) (x : Fin d → A) := ∏ i, p (x i)

def tailMass (p : A → ℝ) (S : Finset A) (h d : ℕ) :=
  ∑ x : Fin d → A, if h ≤ (absent S x).card then wordMass p x else 0

omit [Fintype A] in
theorem absent_head {d : ℕ} (S : Finset A) (a : A) (x : Fin d → A) :
    absent S (Fin.cons a x : Fin (d+1) → A) = absent (S.erase a) x := by
  ext b
  simp only [absent,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and,
    Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,Finset.mem_erase]
  simp only [not_or,ne_eq,eq_comm (a:=a)]
  tauto

omit [Fintype A] [DecidableEq A] in
theorem word_head {d : ℕ} (p : A → ℝ) (a : A) (x : Fin d → A) :
    wordMass p (Fin.cons a x : Fin (d+1) → A) = p a * wordMass p x := by
  simp [wordMass,Fin.prod_univ_succ]

theorem tail_head (p : A → ℝ) (S : Finset A) (h d : ℕ) :
    tailMass p S h (d+1) = ∑ a, p a * tailMass p (S.erase a) h d := by
  unfold tailMass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => A)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if h ≤ (absent S (Fin.cons a x : Fin (d+1) → A)).card then
    wordMass p (Fin.cons a x : Fin (d+1) → A) else 0) = _
  rw [absent_head,word_head]
  split <;> simp

theorem tail_recurrence (p : A → ℝ) (np : ∑ a, p a = 1)
    {q : ℝ} {h : ℕ} {F : ℕ → ℕ → ℝ} (step : evolves q F)
    (empty : ∀ j, F 0 j = 0)
    (init : ∀ r, F r 0 = if h ≤ r then 1 else 0)
    (S : Finset A) (uniform : ∀ a ∈ S, p a = q) (d : ℕ) :
    tailMass p S h d = F S.card d := by
  induction d generalizing S with
  | zero => simp [tailMass,absent,wordMass,init]
  | succ d ih =>
    rw [tail_head]
    have e (a) : tailMass p (S.erase a) h d =
        if a ∈ S then F (S.card-1) d else F S.card d := by
      rw [ih _ (fun i hi => uniform i (Finset.mem_of_mem_erase hi))]
      split
      next g => rw [Finset.card_erase_of_mem g]
      next g => rw [Finset.erase_eq_of_notMem g]
    have s : ∑ a ∈ S, p a = S.card*q := by
      simp only [Finset.sum_congr rfl uniform,Finset.sum_const,nsmul_eq_mul]
    have t : ∑ a ∈ Sᶜ, p a = 1-S.card*q := by
      linarith only [Finset.sum_add_sum_compl S p,np,s]
    rw [← Finset.sum_add_sum_compl S]
    have u : ∀ a ∈ S, p a * tailMass p (S.erase a) h d = p a * F (S.card-1) d :=
      fun a g => by rw [e,ite_eq_left g]
    have v : ∀ a ∈ Sᶜ, p a * tailMass p (S.erase a) h d = p a * F S.card d :=
      fun a g => by rw [e,ite_eq_right (Finset.mem_compl.mp g)]
    rw [Finset.sum_congr rfl u,Finset.sum_congr rfl v,← Finset.sum_mul,← Finset.sum_mul,s,t]
    cases S.card with
    | zero => simp [empty]
    | succ r => rw [step,Nat.cast_succ,Nat.succ_sub_one,add_comm]

theorem iid_Z (p : A → ℝ) (np : ∑ a, p a = 1)
    (S : Finset A) {q : ℝ} (uniform : ∀ a ∈ S, p a = q) (d : ℕ) :
    tailMass p S 1 d = Z q S.card d := by
  exact tail_recurrence p np (evolves_Z q) (by simp [Z,hit])
    (by intro r; cases r <;> simp [Z,hit]) S uniform d

theorem iid_Y (p : A → ℝ) (np : ∑ a, p a = 1)
    (S : Finset A) {q : ℝ} (uniform : ∀ a ∈ S, p a = q) (d : ℕ) :
    tailMass p S 2 d = Y q S.card d := by
  refine tail_recurrence p np (evolves_Y q) (by simp [Y,Z,hit]) ?_ S uniform d
  intro r
  match r with
  | 0 | 1 | _+2 => simp [Y,Z,hit]

theorem only_missing (p : A → ℝ) (np : ∑ a, p a = 1) (S : Finset A)
    {q : ℝ} (uniform : ∀ a ∈ S, p a = q) (d : ℕ) {a : A} (ha : a ∈ S) :
    (∑ x : Fin d → A, if absent S x = {a} then wordMass p x else 0) =
      Z q S.card d - Z q (S.card-1) d := by
  have unique (x : Fin d → A) : absent (S.erase a) x = (absent S x).erase a := by
    ext b
    simp only [absent,Finset.mem_sdiff,Finset.mem_erase]
    tauto
  have point (x : Fin d → A) : (if absent S x = {a} then wordMass p x else 0) =
      (if 1 ≤ (absent S x).card then wordMass p x else 0) -
      (if 1 ≤ (absent (S.erase a) x).card then wordMass p x else 0) := by
    rw [unique]
    by_cases e : a ∈ absent S x
    · rw [Finset.card_erase_of_mem e]
      have m := Finset.card_pos.mpr (show (absent S x).Nonempty from ⟨a,e⟩)
      by_cases u : (absent S x).card = 1
      · obtain ⟨b,l⟩ := Finset.card_eq_one.mp u
        have eq : a = b := by simpa [l] using e
        simp [l,eq]
      · have h : absent S x ≠ {a} := fun g => u (by simp [g])
        simp [h,show 1 ≤ (absent S x).card by omega,
          show 1 ≤ (absent S x).card-1 by omega]
    · have h : absent S x ≠ {a} := fun g => e (by simp [g])
      simp [h,Finset.erase_eq_of_notMem e]
  have l := iid_Z p np (S.erase a) (fun i hi => uniform i (Finset.mem_of_mem_erase hi)) d
  rw [Finset.card_erase_of_mem ha] at l
  rw [← iid_Z p np S uniform d,← l,Finset.sum_congr rfl (fun x _ => point x),
    Finset.sum_sub_distrib]
  rfl

end Response.Regular
