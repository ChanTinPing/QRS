module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Balance
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]

def mean (f : Ω → ℝ) := (∑ w, f w) / Fintype.card Ω
def centered (f : Ω → ℝ) (w : Ω) := f w - mean f

theorem centered_sum (f : Ω → ℝ) : ∑ w, centered f w = 0 := by
  simp only [centered,mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_ne_zero (α := Ω))),sub_self]

/-- Swap the first observation across two copies, leaving the second
observation on the first copy untouched. -/
theorem decorrelate (f g : Ω → ℝ) (e : Equiv.Perm (Ω × Ω))
    (hf : ∀ x, f (e x).1 = f x.2) (hg : ∀ x, g (e x).1 = g x.1) :
    ∑ w, centered f w * centered g w = 0 := by
  have h := Equiv.sum_comp e (fun x => centered f x.1 * centered g x.1)
  have h₁ (x : Ω × Ω) : centered f (e x).1 = centered f x.2 := by simp [centered,hf]
  have h₂ (x : Ω × Ω) : centered g (e x).1 = centered g x.1 := by simp [centered,hg]
  simp only [h₁,h₂,Fintype.sum_prod_type,← sum_mul,centered_sum,zero_mul,sum_const_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_assoc,← mul_sum] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (Fintype.card_ne_zero (α := Ω)))

theorem centered_unit (f : Ω → ℝ) (h : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (w : Ω) :
    |centered f w| ≤ 1 := by
  have h₀ : 0 ≤ mean f := div_nonneg (sum_nonneg fun x _ => (h x).1) (by positivity)
  have h₁ : mean f ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := Ω)) : (0:ℝ) < Fintype.card Ω)).mpr
    exact (sum_le_sum (s := univ) fun x _ => (h x).2).trans_eq (by simp)
  unfold centered
  rw [abs_le]
  constructor <;> linarith [(h w).1,(h w).2]

theorem variance (f : I → Ω → ℝ) (h : ∀ i w, f i w ∈ Set.Icc (0:ℝ) 1)
    (B : I → Finset I)
    (he : ∀ i j, j ∉ B i → ∃ e : Equiv.Perm (Ω × Ω),
      (∀ x, f i (e x).1 = f i x.2) ∧ ∀ x, f j (e x).1 = f j x.1) :
    ∑ w, (∑ i, centered (f i) w)^2 ≤
      ∑ i, (B i).card * (Fintype.card Ω:ℝ) := by
  classical
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  have hx : ∑ j ∈ B i, (Fintype.card Ω:ℝ) = (B i).card * (Fintype.card Ω:ℝ) := by simp
  have swap (w : Ω) (j : I) := mul_comm (centered (f j) w) (centered (f i) w)
  simp_rw [swap]
  rw [← hx]
  rw [← sum_subset (subset_univ (B i)) (f := fun j =>
    ∑ w, centered (f i) w * centered (f j) w) (by
      intro j _ hj
      obtain ⟨e,h₁,h₂⟩ := he i j hj
      exact decorrelate _ _ e h₁ h₂)]
  apply sum_le_sum
  intro j _
  have ht (w : Ω) : centered (f i) w * centered (f j) w ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (centered_unit _ (h i) w)).trans (centered_unit _ (h j) w))
  exact (sum_le_sum (s := univ) fun w _ => ht w).trans_eq (by simp)
end Response.ER.Balance

end
open Finset
open scoped Classical
noncomputable section
namespace Response.ER.Balance
variable {Ω I T : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype T]

def balanced (f : T → I → Ω → ℝ) (δ : ℝ) :=
  univ.filter (fun w => ∀ j, |∑ i, centered (f j i) w| ≤ δ)

theorem simultaneous (f : T → I → Ω → ℝ) (h : ∀ t i w, f t i w ∈ Set.Icc (0:ℝ) 1)
    (B : I → Finset I)
    (he : ∀ t i j, j ∉ B i → ∃ e : Equiv.Perm (Ω × Ω),
      (∀ x, f t i (e x).1 = f t i x.2) ∧ ∀ x, f t j (e x).1 = f t j x.1)
    {δ : ℝ} (hd : 0 < δ)
    (hb : 2 * Fintype.card T * ∑ i, ((B i).card:ℝ) ≤ δ^2) :
    Fintype.card Ω ≤ 2 * (balanced f δ).card := by
  let cost (w : Ω) := ∑ t, (∑ i, centered (f t i) w)^2
  have hu : ∑ w, cost w ≤ δ^2 * (Fintype.card Ω:ℝ) / 2 := by
    unfold cost
    rw [sum_comm]
    apply (sum_le_sum fun t _ => variance (f t) (h t) B (he t)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))]
  have hl (w : Ω) : δ^2 ≤ cost w + if w ∈ balanced f δ then δ^2 else 0 := by
    split
    · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    rename_i hh
    simp only [balanced,mem_filter,mem_univ,true_and] at hh
    push Not at hh
    obtain ⟨t,ht⟩ := hh
    rw [add_zero]
    have ht' := pow_le_pow_left₀ hd.le ht.le 2
    rw [sq_abs] at ht'
    exact ht'.trans (single_le_sum (f := fun t => (∑ i, centered (f t i) w)^2)
      (fun _ _ => sq_nonneg _) (mem_univ t))
  have hq := sum_le_sum (s := univ) fun w _ => hl w
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul] at hq
  have hx : (Fintype.card Ω:ℝ) ≤ 2 * (balanced f δ).card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < δ^2)
    linarith
  exact_mod_cast hx
end Response.ER.Balance
