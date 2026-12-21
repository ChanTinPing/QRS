module

public import Response.Zigzag.Swap
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

abbrev Pair (I A : Type) := (I → A) × (I → A)

def join (S : Finset I) (z : Pair I A) (i : I) :=
  if i ∈ S then z.1 i else z.2 i

def flipAt (i : I) (z : Pair I A) : Pair I A :=
  (fun j => if j = i then z.2 j else z.1 j,
   fun j => if j = i then z.1 j else z.2 j)

omit [Fintype I] [Fintype A] in
theorem involutive (i : I) : Function.Involutive (flipAt (A := A) i) := by
  intro z
  ext j <;> by_cases h : j = i <;> simp [flipAt,h]

omit [Fintype I] [Fintype A] in
theorem flip_join {i : I} {S : Finset I} (hi : i ∈ S) (z : Pair I A) :
    join S (flipAt i z) = join (S.erase i) z := by
  ext j
  by_cases h : j = i
  · subst j; simp [join,flipAt,hi]
  simp [join,flipAt,h]

structure Removal (f : (I → A) → ℝ) where
  old : I → (I → A) → ℝ
  le : ∀ i x, old i x ≤ f x
  localize : ∀ i x y, (∀ j, j ≠ i → x j = y j) → old i x = old i y

namespace Removal
variable {f : (I → A) → ℝ} (R : Removal f)

def gain (i : I) (x : I → A) := f x - R.old i x

omit [Fintype I] [Fintype A] in
theorem nonneg (i : I) (x : I → A) : 0 ≤ R.gain i x := sub_nonneg.mpr (R.le i x)

theorem one {i : I} {S : Finset I} (hi : i ∈ S) :
    ∑ z : Pair I A, f z.1 * (f (join S z) - f (join (S.erase i) z)) ≤
      ∑ z : Pair I A, R.gain i z.1 * R.gain i (join S z) := by
  let e : Equiv.Perm (Pair I A) :=
    ⟨flipAt i,flipAt i,involutive i,involutive i⟩
  have he := Equiv.sum_comp e (fun z => R.old i z.1 * f (join S z))
  have h (z : Pair I A) : R.old i (e z).1 = R.old i z.1 :=
    R.localize i _ _ fun j hj => by change (flipAt i z).1 j = z.1 j; simp [flipAt,hj]
  have h' (z : Pair I A) : join S (e z) = join (S.erase i) z := flip_join hi z
  simp only [h,h'] at he
  simp only [mul_sub,sum_sub_distrib]
  have hstep (z : Pair I A) :
      (f z.1 * f (join S z) - f z.1 * f (join (S.erase i) z)) +
      (R.old i z.1 * f (join (S.erase i) z) - R.old i z.1 * f (join S z)) ≤
      R.gain i z.1 * R.gain i (join S z) := by
    have hr : R.old i (join (S.erase i) z) = R.old i (join S z) :=
      R.localize i _ _ fun j hj => by simp [join,hj]
    have hn := mul_nonneg (R.nonneg i z.1) (R.nonneg i (join (S.erase i) z))
    unfold gain at *
    rw [hr] at hn
    linarith only [hn]
  have hh := sum_le_sum (s := univ) fun z _ => hstep z
  simp only [sum_add_distrib,sum_sub_distrib,he,sub_self,add_zero] at hh
  exact hh

end Removal

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Removal
variable {f : (I → A) → ℝ} (R : Removal f)

def cost (S : Finset I) :=
  ∑ i ∈ S, ∑ z : Pair I A, R.gain i z.1 * R.gain i (join S z)

def corr (f : (I → A) → ℝ) (S : Finset I) :=
  ∑ z : Pair I A, f z.1 * (f (join S z) - f z.2)

theorem charge (B : ℕ → ℝ)
    (h : ∀ S : Finset I, S.Nonempty → R.cost S ≤ (S.card:ℝ)*B (S.card-1)) (S : Finset I) :
    corr f S ≤ ∑ i ∈ range S.card, B i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [corr,show ∀ z : Pair I A, join ∅ z = z.2 by intro z;ext;simp [join]]
    have hw (i : I) (hi : i ∈ S) :
        corr f S - ∑ j ∈ range (S.card-1), B j ≤
          ∑ z : Pair I A, R.gain i z.1 * R.gain i (join S z) := by
      have hh := ih (S.erase i) (erase_ssubset hi)
      rw [card_erase_of_mem hi] at hh
      apply (sub_le_sub_left hh _).trans
      unfold corr
      rw [← sum_sub_distrib]
      simp only [← mul_sub,sub_sub_sub_cancel_right]
      exact R.one hi
    have hu := (sum_le_sum hw).trans (h S hs)
    rw [sum_const,nsmul_eq_mul] at hu
    have hp : 0 < S.card := card_pos.mpr hs
    have hl := le_of_mul_le_mul_left hu (show 0 < (S.card:ℝ) by exact_mod_cast hp)
    conv_rhs => rw [← Nat.sub_add_cancel hp,sum_range_succ]
    linarith

theorem variance (B : ℕ → ℝ)
    (h : ∀ S : Finset I, S.Nonempty → R.cost S ≤ (S.card:ℝ)*B (S.card-1)) :
    ∑ z : Pair I A, (f z.1 - f z.2)^2 ≤ 2 * ∑ i ∈ range (Fintype.card I), B i := by
  have hh := R.charge B h univ
  rw [card_univ,corr] at hh
  have hi (z : Pair I A) : join univ z = z.1 := by ext;simp [join]
  simp only [hi] at hh
  have he := Equiv.sum_comp (Equiv.prodComm (I → A) (I → A))
    (fun z => f z.1 * (f z.1 - f z.2))
  simp only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap] at he
  have hs (z : Pair I A) : (f z.1 - f z.2)^2 =
      f z.1*(f z.1-f z.2)+f z.2*(f z.2-f z.1) := by ring
  simp only [hs,sum_add_distrib,he]
  linarith

end Removal

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

structure System (I A : Type) where
  w : (I → A) → Finset I → ℝ
  nn : ∀ x T, 0 ≤ w x T
  pos : ∀ x, 0 < w x ∅
  depends : ∀ T x y, (∀ i ∈ T, x i = y i) → w x T = w y T

namespace System
variable (W : System I A)

def Z (x : I → A) := ∑ T, W.w x T
def F (x : I → A) := log (W.Z x)
def deleted (i : I) (x : I → A) := ∑ T : Finset I, if i ∈ T then 0 else W.w x T

omit [Fintype A] in
theorem smaller (i : I) (x : I → A) : W.deleted i x ≤ W.Z x := by
  unfold Z deleted
  exact sum_le_sum fun T _ => by split; exact W.nn x T;exact le_rfl

omit [Fintype A] in
theorem positive (i : I) (x : I → A) : 0 < W.deleted i x := by
  apply sum_pos' _ ⟨∅,mem_univ _,by simpa using W.pos x⟩
  intro T _
  split
  · exact le_rfl
  exact W.nn x T

omit [Fintype A] in
theorem strict (x : I → A) : 0 < W.Z x :=
  (W.pos x).trans_le (single_le_sum (f := W.w x) (fun T _ => W.nn x T) (mem_univ _))

def removal : Removal W.F where
  old := fun i x => log (W.deleted i x)
  le := fun i x => log_le_log (W.positive i x) (W.smaller i x)
  localize := by
    intro i x y h
    apply congrArg log
    apply sum_congr rfl
    intro T _
    split
    · rfl
    next hn => exact W.depends _ _ _ fun j hj => h j (by rintro rfl; contradiction)

def prob (x : I → A) (T : Finset I) := W.w x T / W.Z x
def marginal (i : I) (x : I → A) :=
  ∑ T : Finset I, if i ∈ T then W.prob x T else 0

omit [Fintype A] in
theorem normalize (x : I → A) : ∑ T, W.prob x T = 1 := by
  unfold prob
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,show ∑ T, W.w x T = W.Z x from rfl,div_self (W.strict x).ne']

omit [Fintype A] in
theorem ratio (i : I) (x : I → A) :
    W.marginal i x * W.Z x + W.deleted i x = W.Z x := by
  rw [marginal,sum_mul,deleted,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : i ∈ T
  · simp [h,prob,(W.strict x).ne']
  simp [h]

omit [Fintype A] in
theorem increment {i : I} {x : I → A} {L : ℝ} (h : W.removal.gain i x ≤ L) :
    W.removal.gain i x ≤ (1+L)*W.marginal i x := by
  let g := W.removal.gain i x
  have he : exp g = W.Z x / W.deleted i x := by
    change exp (log (W.Z x)-log (W.deleted i x)) = _
    rw [exp_sub,exp_log (W.strict x),exp_log (W.positive i x)]
  have hh := add_one_le_exp g
  rw [he,le_div_iff₀ (W.positive i x),show W.deleted i x = W.Z x-W.marginal i x*W.Z x by linarith [W.ratio i x]] at hh
  have hm : 0 ≤ W.marginal i x := by
    exact nonneg_of_mul_nonneg_left (by linarith [W.ratio i x,W.smaller i x]) (W.strict x)
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_right h 1) hm)
  apply le_of_mul_le_mul_right _ (W.strict x)
  change g * _ ≤ (1+g)*_ * _
  linarith

end System

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace System
variable (W : System I A)

def common (S : Finset I) (x y : I → A) :=
  ∑ T, ∑ U, W.prob x T * W.prob y U * ((S ∩ T ∩ U).card : ℝ)

omit [Fintype A] in
theorem identity (S : Finset I) (x y : I → A) :
    ∑ i ∈ S, W.marginal i x * W.marginal i y = W.common S x y := by
  simp only [marginal,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,common]
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  have he : S ∩ T ∩ U = S.filter (fun i => i ∈ T ∧ i ∈ U) := by
    ext i;simp
  rw [he,mul_comm (W.prob x T * W.prob y U),← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hx : i ∈ T <;> by_cases hy : i ∈ U <;> simp [hx,hy]

theorem bound {L : ℝ} (h : ∀ i x, W.removal.gain i x ≤ L) (S : Finset I) :
    W.removal.cost S ≤ (1+L)^2 * ∑ z : Pair I A, W.common S z.1 (join S z) := by
  rw [Removal.cost,sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← W.identity,mul_sum]
  apply sum_le_sum
  intro i _
  have h1 := W.increment (h i z.1)
  have h2 := W.increment (h i (join S z))
  exact (mul_le_mul h1 h2 (W.removal.nonneg _ _) ((W.removal.nonneg _ _).trans h1)).trans_eq
    (by ring)

end System

def harm (n : ℕ) := ∑ i ∈ range n, 1/((i:ℝ)+1)

theorem estimate (n : ℕ) :
    harm n ≤ 1+log (n:ℝ) := by
  induction n with
  | zero => norm_num [harm]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n;norm_num [harm]
    have hx : 0 < (n:ℝ) := by positivity
    have hy := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1:ℝ) by positivity)
    rw [log_div hx.ne' (by positivity)] at hy
    have hq : (n:ℝ)/(n+1:ℝ) + 1/(n+1:ℝ) = 1 := by
      rw [← add_div,div_self (by positivity)]
    unfold harm at ih
    rw [harm,sum_range_succ,Nat.cast_succ]
    linarith

def fee (n r i : ℕ) := (r:ℝ)/((i:ℝ)+1)+(if n ≤ i+r then 1 else 0)

theorem fee_sum (n r : ℕ) :
    ∑ i ∈ range n, fee n r i ≤ r * (2+log (n:ℝ)) := by
  have hh : (range n).filter (fun i => n ≤ i+r) ⊆ Ico (n-r) n := by
    intro i hi
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  have ht : ((range n).filter (fun i => n ≤ i+r)).card ≤ r :=
    (card_le_card hh).trans (by rw [Nat.card_Ico];omega)
  have ha := mul_le_mul_of_nonneg_left (estimate n) (by positivity : 0 ≤ (r:ℝ))
  have he (i : ℕ) : (r:ℝ)/((i:ℝ)+1) = r*(1/((i:ℝ)+1)) := by rw [← mul_div_assoc,mul_one]
  simp only [fee,he,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold harm at ha
  linarith [show (((range n).filter (fun i => n ≤ i+r)).card:ℝ) ≤ r by exact_mod_cast ht]

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace System
variable (W : System I A)

omit [Fintype A] in
theorem prob_nn (x : I → A) (T : Finset I) : 0 ≤ W.prob x T :=
  div_nonneg (W.nn _ _) (W.strict _).le

omit [Fintype A] in
theorem common_le (S : Finset I) (x y : I → A) :
    W.common S x y ≤ S.card := by
  have hh (T U : Finset I) : ((S ∩ T ∩ U).card:ℝ) ≤ S.card := by
    exact_mod_cast card_le_card (show S ∩ T ∩ U ⊆ S from
      (inter_subset_left).trans inter_subset_left)
  apply le_trans (b := ∑ T, ∑ U, W.prob x T * W.prob y U * S.card)
  · exact sum_le_sum fun T _ => sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
      (hh T U) (mul_nonneg (W.prob_nn _ _) (W.prob_nn _ _))
  simp only [← sum_mul,← mul_sum,W.normalize,mul_one,one_mul,le_refl]

theorem spread {r : ℕ} {L : ℝ} (hl : ∀ i x, W.removal.gain i x ≤ L)
    (h : ∀ S : Finset I, S.card+r ≤ Fintype.card I →
      ∑ z : Pair I A, W.common S z.1 (join S z) ≤ r * (Fintype.card (I → A):ℝ)^2) :
    ∑ z : Pair I A, (W.F z.1-W.F z.2)^2 ≤
      2*(1+L)^2*(Fintype.card (I → A):ℝ)^2 * (r*(2+log (Fintype.card I))) := by
  let a := (Fintype.card (I → A):ℝ)^2
  have ha : 0 ≤ a := by unfold a; positivity
  let B := fun i => (1+L)^2*a * fee (Fintype.card I) r i
  apply (W.removal.variance B ?_).trans
  · unfold B a
    rw [← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left (fee_sum _ _) (by positivity))
    exact le_of_eq (by ring)
  intro S hs
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  apply (W.bound hl S).trans
  unfold B fee
  rw [Nat.cast_sub (card_pos.mpr hs),Nat.cast_one,sub_add_cancel]
  split
  · have hh := sum_le_sum (s := univ) fun (z : Pair I A) _ => W.common_le S z.1 (join S z)
    rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at hh
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    change (1+L)^2*(a*S.card) ≤ _
    have hc : 1 ≤ (r:ℝ)/S.card+1 := le_add_of_nonneg_left (by positivity)
    exact (le_mul_of_one_le_right (by positivity) hc).trans_eq (by ring)
  next hn =>
    apply (mul_le_mul_of_nonneg_left (h S (by omega)) (sq_nonneg _)).trans
    change (1+L)^2*(r*a) ≤ _
    field_simp
    exact le_of_eq (by ring)

end System

end Response.Zigzag.Replica
end
