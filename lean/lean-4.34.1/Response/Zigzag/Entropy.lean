module

public import Response.Zigzag.Indexed
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Tensor
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def av (f : X → ℝ) := (∑ x, f x) / Fintype.card X

omit [Nonempty X] in
theorem add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  rw [av,av,av,sum_add_distrib,add_div]

omit [Nonempty X] in
theorem sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  rw [av,av,av,sum_sub_distrib,sub_div]

omit [Nonempty X] in
theorem mul (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := by
  rw [av,av,← mul_sum,mul_div_assoc]

omit [Nonempty X] in
theorem right (a : ℝ) (f : X → ℝ) : av (fun x => f x * a) = av f * a := by
  rw [av,av,← sum_mul,div_mul_eq_mul_div]

omit [Nonempty X] in
theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

omit [Nonempty X] [Fintype I] in
theorem sum (s : Finset I) (f : I → X → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem const (a : ℝ) : av (fun _ : X => a) = a := by
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem pos {f : X → ℝ} (h : ∀ x, 0 < f x) : 0 < av f := by
  unfold av
  exact div_pos (sum_pos (fun x _ => h x) univ_nonempty) (by exact_mod_cast Fintype.card_pos)

omit [Nonempty X] [Nonempty Y] in
theorem pair (f : X × Y → ℝ) :
    av (fun x => av (fun y => f (x,y))) = av f := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    mul_inv_rev,← sum_mul,mul_assoc]

end Tensor

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Tensor
variable {W B : (I → A) → ℝ} {i : I} {S : Finset I} [Nonempty A]

def mix (W : (I → A) → ℝ) (S : Finset I) (x : I → A) :=
  av fun y => W (join S (x,y))

theorem strict (h : ∀ x, 0 < W x) (S : Finset I) (x : I → A) :
    0 < mix W S x := pos fun _ => h _

omit [Nonempty A] in
theorem irrelevant (W : (I → A) → ℝ) (i : I) (S : Finset I)
    (x y : I → A) (h : ∀ j, j ≠ i → x j = y j) :
    mix W (S.erase i) x = mix W (S.erase i) y := by
  have he (u : I → A) : join (S.erase i) (x,u) = join (S.erase i) (y,u) := by
    ext j
    by_cases hh : j = i
    · subst j;simp [join]
    simp [join,h j hh]
  simp only [mix,he]

omit [Nonempty A] in
theorem tower (hi : i ∈ S) (W : (I → A) → ℝ)
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → B x = B y) :
    av (fun x => B x * mix W S x) = av (fun x => B x * mix W (S.erase i) x) := by
  let e : Equiv.Perm (Pair I A) := ⟨flipAt i,flipAt i,involutive i,involutive i⟩
  have he := Equiv.sum_comp e (fun z => B z.1 * W (join S z))
  have hh (z : Pair I A) : B (e z).1 = B z.1 := by
    apply h
    intro j hj
    change (flipAt i z).1 j = z.1 j
    simp [flipAt,hj]
  have hj (z : Pair I A) : join S (e z) = join (S.erase i) z := flip_join hi z
  simp only [hh,hj] at he
  have ha (T : Finset I) : av (fun x => B x * mix W T x) =
      av (fun z : Pair I A => B z.1 * W (join T z)) := by
    rw [← pair]
    simp only [mul,mix]
  rw [ha,ha,av,av,he]

theorem density (hi : i ∈ S) (h : ∀ x, 0 < W x)
    (hb : ∀ x y, (∀ j, j ≠ i → x j = y j) → B x = B y) :
    av (fun x => B x * (mix W S x / mix W (S.erase i) x)) = av B := by
  let D x := B x / mix W (S.erase i) x
  have ht := tower (B := D) hi W (by
    intro x y hxy
    unfold D
    rw [hb x y hxy,irrelevant W i S x y hxy])
  have he (x) : D x * mix W S x = B x * (mix W S x / mix W (S.erase i) x) := by
    unfold D;ring
  have hf (x) : D x * mix W (S.erase i) x = B x := div_mul_cancel₀ _ (strict h _ _).ne'
  simp only [he,hf] at ht
  exact ht

end Tensor

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Tensor
variable {W B : (I → A) → ℝ} {i : I} {S : Finset I} [Nonempty A]

def gap (u v : ℝ) := u * log (u/v) + (v-u)

theorem dual {u v d : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    u * log d ≤ gap u v + (v*d-v) := by
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hv hd) hu)
  rw [log_div (by positivity) hu.ne',log_mul hv.ne' hd.ne'] at hh
  have ht := mul_le_mul_of_nonneg_left hh hu.le
  rw [mul_sub u _ 1,mul_div_cancel₀ _ hu.ne'] at ht
  rw [gap,log_div hu.ne' hv.ne']
  linarith

def partialCost (W : (I → A) → ℝ) (S : Finset I) :=
  av fun x => W x * log (mix W S x)

theorem change (hi : i ∈ S) (h : ∀ x, 0 < W x) (hp : ∀ x, 0 < B x)
    (hb : ∀ x y, (∀ j, j ≠ i → x j = y j) → B x = B y) :
    partialCost W S - partialCost W (S.erase i) ≤ av fun x => gap (W x) (B x) := by
  have hh (x : I → A) := dual (h x) (hp x)
    (div_pos (strict h S x) (strict h (S.erase i) x))
  have ht := mono hh
  rw [add,sub,density hi h hb,sub_self,add_zero] at ht
  simp only [log_div (strict h _ _).ne' (strict h _ _).ne',mul_sub,sub] at ht
  exact ht

theorem tensor (B : I → (I → A) → ℝ) (h : ∀ x, 0 < W x) (hp : ∀ i x, 0 < B i x)
    (hb : ∀ i x y, (∀ j, j ≠ i → x j = y j) → B i x = B i y) :
    av (fun x => W x * log (W x)) - av W * log (av W) ≤
      av (fun x => ∑ i, gap (W x) (B i x)) := by
  have hh (S : Finset I) : partialCost W S - partialCost W ∅ ≤
      ∑ i ∈ S, av fun x => gap (W x) (B i x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hx := change (mem_insert_self i S) h (hp i) (hb i)
      rw [erase_insert hi] at hx
      rw [sum_insert hi]
      linarith
  have h1 (x : I → A) : mix W ∅ x = av W := by
    have he (y) : join ∅ (x,y) = y := by ext;simp [join]
    simp only [mix,he]
  have h2 (x : I → A) : mix W univ x = W x := by
    have he (y) : join univ (x,y) = x := by ext;simp [join]
    simp only [mix,he,const]
  have hh' := hh univ
  simp only [partialCost,h1,h2,right] at hh'
  rw [sum]
  exact hh'

end Tensor
namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

def mgf (f : (I → A) → ℝ) (t : ℝ) := av fun x => exp (t*f x)

theorem mgf_pos (f : (I → A) → ℝ) (t : ℝ) : 0 < mgf f t :=
  pos fun _ => exp_pos _

theorem small {u v : ℝ} (h : |u-v| ≤ 1) :
    gap (exp u) (exp v) ≤ exp u*(u-v)^2 := by
  have hh : |v-u| ≤ 1 := by rwa [abs_sub_comm]
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hh)).2
  rw [exp_sub] at he
  have hx := mul_le_mul_of_nonneg_left he (exp_pos u).le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (exp_pos u).ne'] at hx
  rw [gap,← exp_sub,log_exp]
  linarith

theorem entropy (D : Removal f)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V) :
    av (fun x => exp (t*f x) * (t*f x)) - mgf f t * log (mgf f t) ≤
      mgf f t * (t^2*V) := by
  have ht := tensor (W := fun x => exp (t*f x)) (fun i x => exp (t*D.old i x))
    (fun _ => exp_pos _) (fun _ _ => exp_pos _)
    (fun i x y hh => by rw [D.localize i x y hh])
  simp only [log_exp] at ht
  apply ht.trans
  unfold mgf
  rw [← right]
  apply mono
  intro x
  have hx (i : I) :
      gap (exp (t*f x)) (exp (t*D.old i x)) ≤
        exp (t*f x) * (t^2*(D.gain i x)^2) := by
    rw [Removal.gain,← mul_pow,mul_sub]
    apply small
    rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (D.le i x))]
    exact h i x
  have he := sum_le_sum (s := univ) fun i _ => hx i
  rw [← mul_sum,← mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hv x) (sq_nonneg _)) (exp_pos _).le)

end Tensor
namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

theorem midpoint (f : (I → A) → ℝ) (t : ℝ) :
    mgf f t * (log (mgf f t) - 2*log (mgf f (t/2))) ≤
    av (fun x => exp (t*f x) * (t*f x)) - mgf f t * log (mgf f t) := by
  let m := mgf f t
  let b := mgf f (t/2)
  have hm : 0 < m := mgf_pos _ _
  have hb : 0 < b := mgf_pos _ _
  have hh (x : I → A) :
      exp (t*f x) * (log m - log b) + exp (t*f x) ≤
      exp (t*f x) * (t*f x)*(2:ℝ)⁻¹ + m/b * exp (t/2*f x) := by
    have hy := dual (exp_pos (t*f x)) (mul_pos (div_pos hm hb) (exp_pos (t/2*f x))) zero_lt_one
    rw [gap,log_div (exp_pos _).ne' (by positivity),log_mul (by positivity) (exp_pos _).ne',
      log_div hm.ne' hb.ne',log_exp,log_exp,log_one] at hy
    linarith
  have ht := mono hh
  rw [add,add,right,right,mul] at ht
  change m*(log m-log b)+m ≤
    av (fun x => exp (t*f x)*(t*f x))*2⁻¹ + m/b*b at ht
  rw [div_mul_cancel₀ _ hb.ne'] at ht
  change m*(log m - 2*log b) ≤ _ - m*log m
  linarith

theorem halve (D : Removal f)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V) :
    log (mgf f t) ≤ 2*log (mgf f (t/2)) + t^2*V := by
  have he := (midpoint f t).trans (entropy D h hv)
  linarith [le_of_mul_le_mul_left he (mgf_pos f t)]

end Tensor
namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

theorem small_mgf {K : ℝ} (hf : ∀ x, |f x| ≤ K) (hk : |t| * K ≤ 1) :
    log (mgf f t) ≤ t * av f + t^2*K^2 := by
  have hh (x) : exp (t*f x) ≤ 1+t*f x+t^2*K^2 := by
    have ht : |t*f x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans hk
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le ht)).2
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf x) 2) (sq_nonneg t)
    rw [sq_abs] at hp
    linarith
  have ha := mono hh
  rw [add,add,mul,const,const] at ha
  apply (log_le_sub_one_of_pos (mgf_pos f t)).trans
  unfold mgf
  linarith

theorem iterative (D : Removal f)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V)
    (k : ℕ) :
    log (mgf f t) - 2*t^2*V ≤
      (2:ℝ)^k * (log (mgf f (t/2^k)) - 2*(t/2^k)^2*V) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have ht (i x) : |t/2| * D.gain i x ≤ 1 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      linarith [h i x]
    have hi := mul_le_mul_of_nonneg_left (ih ht) (by norm_num : (0:ℝ) ≤ 2)
    rw [show t/2/2^k = t/(2*2^k) by ring] at hi
    rw [pow_succ' (2:ℝ) k]
    rw [← mul_assoc] at hi
    linarith [halve D h hv]

end Tensor

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

theorem log_mgf (D : Removal f)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V) :
    log (mgf f t) ≤ t * av f + 2*t^2*V := by
  let K := ∑ x, |f x|
  have hf (x : I → A) : |f x| ≤ K :=
    single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  by_contra! he
  let u := log (mgf f t) - 2*t^2*V - t*av f
  have hu : 0 < u := by unfold u;linarith
  obtain ⟨k,hk'⟩ := exists_nat_gt (max (|t| * K) (t^2*K^2 / u))
  have hk := hk'.trans_le (show (k:ℝ) ≤ 2^k by
    have he := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) k
    norm_num at he
    linarith)
  have hp : 0 < (2:ℝ)^k := by positivity
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hk
  have ht : |t/2^k| * K ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_one hp]
    exact ha.le
  have hi := (iterative D h hv k).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (small_mgf hf ht) le_rfl) hp.le)
  have hx : 0 ≤ V := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (I → A))
    exact (sum_nonneg fun i _ => sq_nonneg _).trans (hv x)
  have hy : u * 2^k ≤ t^2*K^2 := by
    apply le_trans _ (show t^2*K^2 - 2*t^2*V ≤ t^2*K^2 by
      exact sub_le_self _ (by positivity))
    unfold u
    field_simp at hi
    linarith
  rw [div_lt_iff₀ hu] at hb
  linarith

end Tensor
namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

theorem product (D : Removal f)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V) :
    mgf f t * mgf f (-t) ≤ exp (4*t^2*V) := by
  have he := log_mgf (t := -t) D (by simpa using h) hv
  apply (log_le_iff_le_exp (mul_pos (mgf_pos f t) (mgf_pos f (-t)))).mp
  rw [log_mul (mgf_pos f _).ne' (mgf_pos f _).ne']
  linarith [log_mgf D h hv]

end Tensor
namespace Tensor
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def freq (p : X → Prop) := av (fun x => if p x then 1 else 0)

theorem nonneg (p : X → Prop) : 0 ≤ freq p := by
  unfold freq
  apply le_trans (const (X := X) 0).ge
  exact mono fun x => by split <;> norm_num

omit [Nonempty X] in
theorem high (f : X → ℝ) (p : X → Prop) (a : ℝ)
    (h : ∀ x, p x → a ≤ f x) :
    freq p * exp a ≤ av (fun x => exp (f x)) := by
  rw [freq,← right]
  apply mono
  intro x
  split
  next hx => simpa using exp_le_exp.mpr (h x hx)
  simp [le_of_lt (exp_pos _)]

theorem paley {H : X → ℝ} {m : ℝ} (hm' : 0 ≤ m) (hm : 2*m ≤ av H) :
    m^2 ≤ av (fun x => H x ^ 2) * freq (fun x => m ≤ H x) := by
  let B x := if m ≤ H x then (1:ℝ) else 0
  have hb : ∀ x, B x^2 = B x := by intro x;unfold B;split <;> norm_num
  have hx (x) : H x ≤ H x * B x + m := by
    unfold B;split <;> nlinarith
  have ht := mono hx
  rw [add,const] at ht
  have hn := sum_mul_sq_le_sq_mul_sq univ H B
  simp only [hb] at hn
  have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : m ≤ av (fun x => H x * B x) := by linarith
  apply le_trans _ (show (av (fun x => H x * B x))^2 ≤ av (fun x => H x^2) * av B by
    unfold av
    field_simp
    exact hn)
  exact pow_le_pow_left₀ hm' he _

end Tensor

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Tensor
variable [Nonempty A] {f : (I → A) → ℝ} {t V L : ℝ}

theorem bridge (D : Removal f) (ht : 0 ≤ t)
    (h : ∀ i x, |t| * D.gain i x ≤ 1) (hv : ∀ x, ∑ i, (D.gain i x)^2 ≤ V)
    {H : (I → A) → ℝ} {m u : ℝ} (hm : 0 ≤ m) (hh : 2*m ≤ av H)
    (hu : ∀ x, m ≤ H x → u ≤ f x) (r : ℝ) :
    m^2 * freq (fun x => f x ≤ u-r) ≤
      av (fun x => H x^2) * exp (4*t^2*V-t*r) := by
  have hs : freq (fun x => m ≤ H x) * exp (t*u) ≤ mgf f t :=
    high (fun x => t*f x) _ _ fun x hx => mul_le_mul_of_nonneg_left (hu x hx) ht
  have hl : freq (fun x => f x ≤ u-r) * exp (-t*(u-r)) ≤ mgf f (-t) :=
    high (fun x => -t*f x) _ _ fun x hx => mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr ht)
  have he := (mul_le_mul hs hl (mul_nonneg (nonneg _) (exp_pos _).le)
    (mgf_pos _ _).le).trans (product D h hv)
  rw [mul_mul_mul_comm,← exp_add,show t*u + -t*(u-r) = t*r by ring,
    ← le_div_iff₀ (exp_pos _),← exp_sub] at he
  apply (mul_le_mul_of_nonneg_right (paley hm hh) (nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left he
  exact (const (X := I → A) 0).ge.trans (mono fun _ => sq_nonneg _)

end Tensor
namespace System
variable (W : System I A)

omit [Fintype A] in
theorem marginal_bound (x : I → A) {s : ℕ} (hs : ∀ T, W.w x T ≠ 0 → T.card ≤ s) :
    ∑ i, W.marginal i x ≤ s := by
  unfold marginal
  rw [sum_comm]
  have he : ∑ T, W.prob x T * (s:ℝ) = s := by rw [← sum_mul,W.normalize,one_mul]
  apply le_trans _ he.le
  apply sum_le_sum
  intro T _
  by_cases hz : W.w x T = 0
  · simp [prob,hz]
  rw [← sum_filter,show univ.filter (fun i => i ∈ T) = T by ext;simp,sum_const,nsmul_eq_mul,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs T hz) (W.prob_nn _ _)

omit [Fintype A] in
theorem energy {L : ℝ} (hl : 0 ≤ L) (x : I → A) {s : ℕ}
    (hs : ∀ T, W.w x T ≠ 0 → T.card ≤ s) (h : ∀ i, W.removal.gain i x ≤ L) :
    ∑ i, (W.removal.gain i x)^2 ≤ (1+L)^2*s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (W.marginal_bound x hs) (sq_nonneg (1+L)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sq,sq,mul_assoc]
  exact mul_le_mul (by linarith [h i]) (W.increment (h i)) (W.removal.nonneg i x)
    (by positivity)

end System

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {a s r : ℕ} {t m c : ℝ}
open Tensor

theorem lower (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (a s : ℕ) (x : I → Label n b) :
    w s * count a s x ≤ (model I n b h hp).Z x := by
  rw [count,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (choices I s))
    (fun T _ _ => (model I n b h hp).nn x T))
  apply sum_le_sum
  intro T hT
  split
  next hx => simp [model,hx.1,(mem_powersetCard.mp hT).2]
  simpa only [mul_zero] using (model I n b h hp).nn x T

theorem energy (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hw : ∀ k, w k ≠ 0 → k ≤ r)
    (x : I → Label n b) :
    ∑ i, ((model I n b h hp).removal.gain i x)^2 ≤ (1+log (1+c))^2*r := by
  apply System.energy _ (log_nonneg (by linarith)) x _ (fun i => increment h hp hc hs i x)
  intro T ht
  apply hw
  intro hz
  simp [model,hz] at ht

theorem mean_bound (hb : b ≤ n) (a s : ℕ) (I : Type) [Fintype I] :
    ((Fintype.card I).choose s:ℝ) * ((a+1:ℝ)-((Fintype.card I-s:ℕ):ℝ)*share n b s) *
        chance n b s ≤
      (a+1:ℝ)*av (fun x : I → Label n b => count a s x) := by
  have hh : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  have hp : 0 < (Fintype.card (I → Label n b):ℝ) := by
    rw [Fintype.card_fun];positivity
  rw [av,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [mean (I := I) hb a s]

theorem square_bound (hb : b ≤ n) (hn : 0 < n) (a s : ℕ) (hs : 2*(s*b+b) ≤ n)
    (I : Type) [Fintype I] :
    av (fun x : I → Label n b => (count a s x)^2) ≤
      (Fintype.card I).choose s * chance n b s ^ 2 * row n b (Fintype.card I) a s := by
  have hh : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  have hp : 0 < (Fintype.card (I → Label n b):ℝ) := by
    rw [Fintype.card_fun];positivity
  rw [av,div_le_iff₀ hp]
  linarith only [square (I := I) hb hn a s hs]

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {a s r : ℕ} {t m c : ℝ}
open Tensor

theorem left_tail (I : Type) [Fintype I] (hb : b ≤ n) (hn : 0 < n)
    (hr : 2*(s*b+b) ≤ n)
    (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hw : ∀ k, w k ≠ 0 → k ≤ r)
    (ht : 0 ≤ t) (htc : t * log (1+c) ≤ 1) (hm : 0 < m) (hw' : 0 < w s)
    (ha : (a+1:ℝ)*(2*m) ≤
      (Fintype.card I).choose s * ((a+1:ℝ)-((Fintype.card I-s:ℕ):ℝ)*share n b s) *
        chance n b s) (d : ℝ) :
    m^2 * freq (fun x => (model I n b h hp).F x ≤ log (w s*m)-d) ≤
      (Fintype.card I).choose s * chance n b s ^ 2 * row n b (Fintype.card I) a s *
        exp (4*t^2*((1+log (1+c))^2*r) - t*d) := by
  have hh : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  let : Nonempty (Label n b) := Fintype.card_pos_iff.mp hh
  have he := le_of_mul_le_mul_left (ha.trans (mean_bound hb a s I))
    (show 0 < (a+1:ℝ) by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (square_bound hb hn a s hr I) (exp_pos _).le)
  refine bridge (model I n b h hp).removal ht ?_ (energy h hp hc hs hw)
    hm.le he ?_ d
  · intro i x
    rw [abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (increment h hp hc hs i x) ht).trans htc
  intro x hx
  apply log_le_log (by positivity)
  exact (mul_le_mul_of_nonneg_left hx hw'.le).trans (lower h hp a s x)

end Indexed

end Response.Zigzag.Replica
end
