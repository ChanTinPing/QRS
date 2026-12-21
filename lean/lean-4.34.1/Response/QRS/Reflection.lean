module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Complete monotonicity from reflection and linear growth

Differences in *any* finite list of additive background directions preserve
the translated Gram condition. This uses neither a spectral representation
nor a derivative. The shift space need not be one-dimensional.
-/

open Finset
noncomputable section
namespace Response.QRS.Reflection

/-- A positive first increment forces a later violation of any linear budget. -/
theorem no_rise (g : ℕ → ℝ) (hmid : ∀ n, 2*g (n+1) ≤ g n + g (n+2))
    (hgram : ∀ n, ∀ a : ℝ, 2*a*g n ≤ a^2*g 0 + g (n+n))
    (hbound : ∃ C D : ℝ, ∀ n, g n ≤ C + n*D) : g 1 ≤ g 0 := by
  obtain ⟨C,D,hb⟩ := hbound
  by_contra! hr
  let δ := g 1 - g 0
  have hd : 0 < δ := sub_pos.mpr hr
  have step (n : ℕ) : δ ≤ g (n+1)-g n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [hmid n]
  have rise (n : ℕ) : g 0 + n*δ ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [step n]
  let a := (|D|+1)/δ
  have ha : 0 < a := div_pos (by positivity) hd
  have he : a*δ = |D|+1 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨n,hn⟩ := exists_nat_gt (a^2*g 0+C-2*a*g 0)
  have ub := hb (n+n)
  rw [Nat.cast_add] at ub
  have h1 := mul_le_mul_of_nonneg_left (rise n) (by positivity : 0 ≤ 2*a)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self D) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [h1,h2,hgram n a,ub,congrArg (fun x => (n:ℝ)*x) he,hn,
    Nat.cast_nonneg (α := ℝ) n]

variable {X G : Type*} [AddCommMonoid G]
variable {ι : Type} [Fintype ι]

def quad (K : X → X → G → ℝ) (t : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) :=
  ∑ i, ∑ j, c i*c j*K (x i) (x j) (t + u i + u j)

def Positive (K : X → X → G → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (t : G) (x : ι → X) (u : ι → G) (c : ι → ℝ),
    0 ≤ quad K t x u c

def LinearBudget (K : X → X → G → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (t r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ),
    ∃ C D : ℝ, ∀ n : ℕ, quad K (t+n • r) x u c ≤ C + n*D

def drop (K : X → X → G → ℝ) (r : G) (x y : X) (t : G) :=
  K x y t - K x y (t+r)

def drops (K : X → X → G → ℝ) : List G → X → X → G → ℝ
  | [] => K
  | r :: rs => drop (drops K rs) r

variable {K : X → X → G → ℝ}

theorem Positive.polar (hp : Positive K) (t r : G)
    (x : ι → X) (u : ι → G) (c : ι → ℝ) (a : ℝ) :
    2*a*quad K (t+r) x u c ≤ a^2*quad K t x u c + quad K (t+r+r) x u c := by
  have h := hp t (Sum.elim x x) (Sum.elim u (fun i => r+u i))
    (Sum.elim (fun i => a*c i) (fun i => -c i))
  simp only [quad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at h
  rw [← sub_nonneg]
  refine h.trans_eq ?_
  simp only [quad,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show t + u i + (r+u j) = t+r+u i+u j by ac_rfl,
      show t + (r+u i) + u j = t+r+u i+u j by ac_rfl,
      show t + (r+u i) + (r+u j) = t+r+r+u i+u j by ac_rfl]
  ring

/-- Only single-mark diagonals need a growth estimate. -/
def DiagonalBudget (K : X → X → G → ℝ) : Prop :=
  ∀ (x : X) (t r : G), ∃ C D : ℝ, ∀ n : ℕ, K x x (t+n • r) ≤ C + n*D

theorem Positive.diagonal (hp : Positive K) (hb : DiagonalBudget K) (x : X)
    (t r : G) : K x x (t+r) ≤ K x x t := by
  have p (u v : G) (a : ℝ) : 2*a*K x x (u+v) ≤ a^2*K x x u + K x x (u+v+v) := by
    simpa [quad] using hp.polar u v (fun _ : Unit => x)
      (fun _ => 0) (fun _ => 1) a
  have h := no_rise (fun n => K x x (t+n • r)) ?_ ?_ (hb x t r)
  · simpa only [one_smul,zero_smul,add_zero] using h
  · intro n
    simpa only [add_nsmul,one_smul,two_nsmul,← add_assoc,one_pow,mul_one,one_mul]
      using p (t+n • r) r 1
  · intro n a
    simpa only [add_nsmul,zero_smul,add_zero,← add_assoc] using p t (n • r) a

theorem Positive.budget (hp : Positive K) (hb : DiagonalBudget K) : LinearBudget K := by
  intro ι _ t r x u c
  let f (i : ι) := (c i)^2 * K (x i) (x i) (t + u i + u i)
  refine ⟨(∑ i, ∑ j, (f i + f j))/2,0,fun n => ?_⟩
  rw [mul_zero,add_zero,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  let g (i j : ι) := c i*c j*K (x i) (x j) (t+n • r+u i+u j)
  have hdiag (i : ι) : g i i ≤ f i := by
    unfold g f
    rw [← sq,show t+n • r+u i+u i = (t+u i+u i)+n • r by ac_rfl]
    exact mul_le_mul_of_nonneg_left (hp.diagonal hb _ _ _) (sq_nonneg _)
  have hpair (i j : ι) : g i j + g j i ≤ f i + f j := by
    have h := hp (t+n • r) (fun b : Bool => if b then x i else x j)
      (fun b => if b then u i else u j) (fun b => if b then c i else -c j)
    simp only [quad,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at h
    apply le_trans _ (add_le_add (hdiag i) (hdiag j))
    unfold g
    linarith
  change (∑ i, ∑ j, g i j)*2 ≤ _
  rw [mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j

theorem Positive.decrease (hp : Positive K) (hb : LinearBudget K) (t r : G)
    (x : ι → X) (u : ι → G) (c : ι → ℝ) :
    quad K (t+r) x u c ≤ quad K t x u c := by
  have h := no_rise (fun n => quad K (t+n • r) x u c) ?_ ?_ (hb t r x u c)
  · simpa only [one_smul,zero_smul,add_zero] using h
  · intro n
    simpa only [add_nsmul,one_smul,two_nsmul,← add_assoc,one_pow,mul_one,one_mul]
      using hp.polar (t+n • r) r x u c 1
  · intro n a
    simpa only [add_nsmul,zero_smul,add_zero,← add_assoc]
      using hp.polar t (n • r) x u c a

theorem quad_drop (K : X → X → G → ℝ) (r t : G)
    (x : ι → X) (u : ι → G) (c : ι → ℝ) :
    quad (drop K r) t x u c = quad K t x u c - quad K (t+r) x u c := by
  simp only [quad,drop,mul_sub,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show t+u i+u j+r=t+r+u i+u j by ac_rfl]

theorem Positive.difference (hp : Positive K) (hb : LinearBudget K) (r : G) :
    Positive (drop K r) ∧ LinearBudget (drop K r) := by
  constructor
  · intro ι _ t x u c
    rw [quad_drop]
    exact sub_nonneg.mpr (hp.decrease hb t r x u c)
  · intro ι _ t s x u c
    obtain ⟨C,D,h⟩ := hb t s x u c
    refine ⟨C,D,fun n => ?_⟩
    rw [quad_drop]
    exact (sub_le_self _ (hp _ x u c)).trans (h n)

/-- Every mixed iterated difference remains a translated positive kernel. -/
theorem complete (hp : Positive K) (hb : LinearBudget K) (rs : List G) :
    Positive (drops K rs) ∧ LinearBudget (drops K rs) := by
  induction rs with
  | nil => exact ⟨hp,hb⟩
  | cons r rs ih => exact Positive.difference ih.1 ih.2 r

theorem complete_of_diagonal (hp : Positive K) (hb : DiagonalBudget K) (rs : List G) :
    Positive (drops K rs) := (complete hp (hp.budget hb) rs).1

/-- Scalar algebra for feeding the output difference back as a second mark.
    Use the integrated two-mark form on E - rate • D. -/
theorem firm {rate ee ed h : ℝ} (hr : 0 < rate)
    (ht : 0 ≤ h - 2*rate*(2*rate*ee) + rate^2*(2*rate*ed))
    (hu : h ≤ 2*rate^2*ee) : ee ≤ rate*ed := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*rate^2)
  linarith
end Response.QRS.Reflection
#print axioms Response.QRS.Reflection.complete_of_diagonal
#print axioms Response.QRS.Reflection.firm
