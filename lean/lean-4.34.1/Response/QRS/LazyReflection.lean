module

public import Response.QRS.Reflection
@[expose] public section

/-!
# Fixed counts: the positive shifts are the two fair mixtures

Origin reflection positivity does not require a common odd shift.
With linear growth it is preserved by every product of (I ± shift)/2.
-/

open Finset
noncomputable section
namespace Response.QRS.Reflection
variable {X G : Type*} [AddCommMonoid G] {ι : Type} [Fintype ι]

/-- Only tests based at zero, as for two fixed counts that can be added. -/
def Origin (K : X → X → G → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → X) (u : ι → G) (c : ι → ℝ),
    0 ≤ quad K 0 x u c

def AbsBudget (K : X → X → G → ℝ) : Prop :=
  ∀ (x : X) (t r : G), ∃ C D : ℝ, ∀ n : ℕ, |K x x (t+n • r)| ≤ C + n*D

def half (K : X → X → G → ℝ) (r : G) (b : Bool) (x y : X) (t : G) :=
  if b then (K x y t + K x y (t+r))/2 else (K x y t - K x y (t+r))/2

def halves (K : X → X → G → ℝ) : List (G × Bool) → X → X → G → ℝ
  | [] => K
  | (r,b) :: rs => half (halves K rs) r b

variable {K : X → X → G → ℝ}

def doubled (K : X → X → G → ℝ) (x y : X × G) (t : G) :=
  K x.1 y.1 (t+t+x.2+y.2)

theorem Origin.even (hp : Origin K) : Positive (doubled K) := by
  intro ι _ t x u c
  apply (hp (fun i => (x i).1) (fun i => t+u i+u i+(x i).2) c).trans_eq
  simp only [quad,doubled,zero_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 2
  ac_rfl

theorem AbsBudget.even (hb : AbsBudget K) : DiagonalBudget (doubled K) := by
  intro x t r
  obtain ⟨C,D,h⟩ := hb x.1 (t+t+x.2+x.2) (r+r)
  refine ⟨C,D,fun n => ?_⟩
  have hh := (le_abs_self _).trans (h n)
  rw [smul_add] at hh
  unfold doubled
  rw [show t+n • r+(t+n • r)+x.2+x.2 = t+t+x.2+x.2+(n • r+n • r) by ac_rfl]
  exact hh

theorem Origin.double_le (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) :
    quad K (r+r) x u c ≤ quad K 0 x u c := by
  have h := Positive.decrease hp.even (Positive.budget hp.even hb.even) 0 r
    (fun i => (x i,u i)) (fun _ => 0) c
  simpa only [quad,doubled,add_zero,zero_add] using h

theorem Origin.absolute (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) :
    |quad K r x u c| ≤ quad K 0 x u c := by
  have h := hp.double_le hb r x u c
  have g (a : ℝ) : 2*a*quad K r x u c ≤ a^2*quad K 0 x u c + quad K (r+r) x u c := by
    have h0 := hp (Sum.elim x x) (Sum.elim u (fun i => r+u i))
      (Sum.elim (fun i => a*c i) (fun i => -c i))
    simp only [quad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_add] at h0
    rw [← sub_nonneg]
    refine h0.trans_eq ?_
    simp only [quad,zero_add,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [show u i + (r+u j) = r+u i+u j by ac_rfl,
        show r+u i+(r+u j) = r+r+u i+u j by ac_rfl]
    ring
  exact abs_le.mpr ⟨by linarith [g (-1)],by linarith [g 1]⟩

theorem Origin.half_pos (hp : Origin K) (hb : AbsBudget K) (r : G) (b : Bool) :
    Origin (half K r b) := by
  intro ι _ x u c
  obtain ⟨hl,hu⟩ := abs_le.mp (hp.absolute hb r x u c)
  cases b
  · apply (show 0 ≤ (quad K 0 x u c - quad K r x u c)/2 by linarith).trans_eq
    simp only [quad,half,Bool.false_eq_true,ite_false,mul_div_assoc',mul_sub,zero_add,add_comm _ r,add_assoc]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib]
  · apply (show 0 ≤ (quad K 0 x u c + quad K r x u c)/2 by linarith).trans_eq
    simp only [quad,half,ite_true,mul_div_assoc',mul_add,zero_add,
      add_comm _ r,add_assoc]
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]

theorem AbsBudget.half_bound (hb : AbsBudget K) (r : G) (b : Bool) :
    AbsBudget (half K r b) := by
  intro x t s
  obtain ⟨C,D,h⟩ := hb x t s
  obtain ⟨A,B,g⟩ := hb x (t+r) s
  refine ⟨(C+A)/2,(D+B)/2,fun n => ?_⟩
  have h1 := abs_le.mp (h n)
  have h2 := abs_le.mp (g n)
  unfold half
  rw [add_right_comm t (n • s) r]
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> apply abs_le.mpr <;>
    constructor <;> linarith

theorem lazy_positive (hp : Origin K) (hb : AbsBudget K) (rs : List (G × Bool)) :
    Origin (halves K rs) ∧ AbsBudget (halves K rs) := by
  induction rs with
  | nil => exact ⟨hp,hb⟩
  | cons i rs ih =>
    rcases i with ⟨r,b⟩
    exact ⟨Origin.half_pos ih.1 ih.2 r b,AbsBudget.half_bound ih.2 r b⟩

end Response.QRS.Reflection
#print axioms Response.QRS.Reflection.Origin.absolute
#print axioms Response.QRS.Reflection.lazy_positive
