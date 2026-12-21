module

public import Response.Zigzag.Test
public import Response.Zigzag.Independent
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {k : ℕ}

omit [Fintype I] [Fintype A] in
theorem image_ok (x : A → Label n b) {f : I → A} (hf : Function.Injective f) (T : Finset I) :
    together x (T.image f) ↔ together (x ∘ f) T := by
  constructor
  · intro h i hi j hj hn
    exact h _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hj) (hf.ne hn)
  intro h i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact h a ha b hb (fun he => hn (congrArg f he))

theorem delete_eq (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (i : Fin (k+1))
    (x : Fin (k+1) → Label n b) :
    (model (Fin (k+1)) n b h hp).deleted i x =
    (model (Fin k) n b h hp).Z (x ∘ i.succAbove) := by
  have hs {I A : Type} [Fintype I] (W : System I A) (i : I) (x : I → A) :
      W.deleted i x = ∑ T ∈ univ.filter (fun T : Finset I => i ∉ T), W.w x T := by
    rw [System.deleted,sum_filter]
    simp
  let _ : DecidableEq (Fin (k+1)) := fun _ _ => Classical.propDecidable _
  rw [hs,System.Z]
  symm
  refine sum_bij (fun T _ => T.image i.succAbove) ?_ ?_ ?_ ?_
  · intro T _
    simp [Fin.succAbove_ne]
  · intro T _ U _ he
    exact image_injective (Fin.succAbove_right_injective (p := i)) he
  · intro T ht
    refine ⟨univ.filter (fun j => i.succAbove j ∈ T),mem_univ _,?_⟩
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
    · simp [Fin.succAbove_ne,(mem_filter.mp ht).2]
    simp
  intro T _
  simp only [model, image_ok x (Fin.succAbove_right_injective (p := i)),
    card_image_of_injective _ (Fin.succAbove_right_injective (p := i))]

end Indexed

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
open Tensor
variable {k : ℕ}

theorem omit_av [Nonempty A] (i : Fin (k+1)) (f : (Fin k → A) → ℝ) :
    av (fun x : Fin (k+1) → A => f (x ∘ i.succAbove)) = av f := by
  let e := Fin.insertNthEquiv (fun _ => A) i
  have he : av (fun x : A × (Fin k → A) => f x.2) =
      av (fun x : Fin (k+1) → A => f (x ∘ i.succAbove)) := by
    rw [av,av,Fintype.card_congr e]
    congr 1
    exact Fintype.sum_equiv e _ _ fun x => by
      change f x.2 = f ((i.insertNth x.1 x.2) ∘ i.succAbove)
      congr 1
      ext
      simp
  rw [← he, ← Tensor.pair]
  exact Tensor.const (X := A) (av f)

def center (n b : ℕ) (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (k : ℕ) :=
  av (model (Fin k) n b h hp).F

set_option maxHeartbeats 800000 in
theorem gain_av [Nonempty (Label n b)] (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (i : Fin (k+1)) :
    av ((model (Fin (k+1)) n b h hp).removal.gain i) =
    center n b h hp (k+1) - center n b h hp k := by
  change av (fun x => (model (Fin (k+1)) n b h hp).F x -
    log ((model (Fin (k+1)) n b h hp).deleted i x)) = _
  simp only [delete_eq, Tensor.sub, center]
  exact congrArg (fun t : ℝ => av (model (Fin (k+1)) n b h hp).F - t)
    (omit_av i (model (Fin k) n b h hp).F)

end Indexed

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
open Tensor
variable {k : ℕ} [Nonempty (Label n b)]

theorem successive (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hu : ∀ s, w s ≠ 0 → s ≤ n) :
    (k+1:ℝ) * |center n b h hp (k+1) - center n b h hp k| ≤ (1+log (1+c))*n := by
  let W := model (Fin (k+1)) n b h hp
  have hn : 0 ≤ center n b h hp (k+1) - center n b h hp k := by
    rw [← gain_av h hp (0 : Fin (k+1))]
    exact div_nonneg (sum_nonneg fun x _ => W.removal.nonneg 0 x) (by positivity)
  have he (x : Fin (k+1) → Label n b) : ∑ i, W.removal.gain i x ≤ (1+log (1+c))*n := by
    have hh := sum_le_sum (s := univ) (fun i _ => W.increment (increment h hp hc hs i x))
    rw [← mul_sum] at hh
    apply hh.trans
    have := log_nonneg (show 1 ≤ 1+c by linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply W.marginal_bound
    intro T ht
    apply hu
    intro hz
    exact ht (by simp [W,model,hz])
  have ha := Tensor.mono he
  rw [Tensor.const,Tensor.sum] at ha
  simp only [W,gain_av,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at ha
  rw [abs_of_nonneg hn]
  exact ha

end Indexed

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
open Tensor
variable {k j : ℕ} [Nonempty (Label n b)]

theorem drift (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hu : ∀ s, w s ≠ 0 → s ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (hj : μ/2 ≤ j) (hk : μ/2 ≤ k) :
    |center n b h hp j - center n b h hp k| ≤
      |(j:ℝ)-k| * ((1+log (1+c))*n / (μ/2)) := by
  let f := center n b h hp
  let D := (1+log (1+c))*n / (μ/2)
  have he (r t : ℕ) (hr : μ/2 ≤ r) (ht : r ≤ t) :
      |f t - f r| ≤ ((t:ℝ)-r)*D := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have hh : |f (t+1) - f t| ≤ D := by
        apply (le_div_iff₀ (by positivity : 0 < μ/2)).mpr
        rw [mul_comm]
        apply le_trans _ (successive (b := b) (k := t) h hp hc hs hu)
        have hv : (r:ℝ) ≤ t := by exact_mod_cast ht
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      apply (abs_sub_le _ (f t) _).trans
      apply (add_le_add hh ih).trans_eq
      push_cast;ring
  rcases le_total k j with hjk|hjk
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (k:ℝ) ≤ j))]
    exact he k j hk hjk
  rw [abs_sub_comm,abs_sub_comm (j:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k))]
  exact he j k hj hjk
end Indexed

open Tensor

theorem single [Nonempty A] (f : A → ℝ) (x : A) :
    (f x-av f)^2 ≤ av (fun y => (f x-f y)^2) := by
  have he (y) : (f x-av f)^2 + (2*(f x-av f))*(av f-f y) ≤ (f x-f y)^2 := by
    nlinarith [sq_nonneg (av f - f y)]
  have hh := Tensor.mono he
  rw [Tensor.add,Tensor.const,Tensor.mul,Tensor.sub,Tensor.const,sub_self,mul_zero,add_zero] at hh
  exact hh

theorem second [Nonempty A] (f : A → ℝ) {B : ℝ}
    (h : ∑ z : A × A, (f z.1-f z.2)^2 ≤ B * (Fintype.card A:ℝ)^2) :
    av (fun x => (f x-av f)^2) ≤ B := by
  apply (Tensor.mono (single f)).trans
  rw [Tensor.pair (fun z : A × A => (f z.1-f z.2)^2),av,div_le_iff₀ (by positivity),
    Fintype.card_prod,Nat.cast_mul,← pow_two]
  exact h

theorem translate [Nonempty A] (f : A → ℝ) {B : ℝ}
    (h : av (fun x => (f x-av f)^2) ≤ B) (c : ℝ) :
    av (fun x => (f x-c)^2) ≤ 2*B + 2*(av f-c)^2 := by
  have he (x) : (f x-c)^2 ≤ 2*(f x-av f)^2 + 2*(av f-c)^2 := by
    nlinarith [sq_nonneg (f x-2*av f+c)]
  have hh := Tensor.mono he
  rw [Tensor.add,Tensor.mul,Tensor.const] at hh
  linarith

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
open Tensor

variable {n b k : ℕ} {K μ W B : ℝ}

def array (n b : ℕ) (K : ℝ) (k : ℕ) :=
  (model (Fin k) n b (raw_nn n b K) (raw_pos n b K)).F

def origin (n b : ℕ) (K μ : ℝ) :=
  center n b (raw_nn n b K) (raw_pos n b K) ⌈μ⌉₊

def change (n b : ℕ) (μ : ℝ) := (1+log (1+ceiling n b))*n / (μ/2)

def allowance (B μ k : ℝ) := B * (1+(k-μ)^2/μ)

theorem shift [Nonempty (Label n b)] (h : Tilt.Bracket n b K) (hμ : 1 ≤ μ) (hk : μ/2 ≤ k) :
    (av (array n b K k)-origin n b K μ)^2 ≤
      2*(μ+((k:ℝ)-μ)^2)*(change n b μ)^2 := by
  have hh := Nat.le_ceil μ
  have hμ' : 0 < μ := by linarith
  have he := drift (b := b) (raw_nn n b K) (raw_pos n b K) (ceiling_nn n b)
    (raw_bound h) (raw_support h) hμ' hk (show μ/2 ≤ ⌈μ⌉₊ by linarith)
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,sq_abs] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hi := Nat.ceil_lt_add_one hμ'.le
  have hz : ((⌈μ⌉₊:ℝ)-μ)^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ((k:ℝ)+⌈μ⌉₊-2*μ)]

theorem cost (hμ : 1 ≤ μ) (hw : 0 < W) {D V : ℝ} (hd : 0 ≤ D)
    (hv : 2*V ≤ B*W^2) (hc : 4*μ*D ≤ B*W^2) (k : ℝ) :
    (2*V + 2*(2*(μ+(k-μ)^2)*D))/W^2 ≤ 2*allowance B μ k := by
  have hm : 0 < μ := by linarith
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (le_trans (by positivity) hc) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (k-μ))
  rw [allowance,div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv hm.le,mul_le_mul_of_nonneg_right hc hm.le,
    show 0 ≤ B * W^2 * (k-μ)^2 by positivity]

end Indexed

namespace Indexed
open Tensor

variable {n b k : ℕ} {K μ W B L R g : ℝ}

theorem test_av (f : A → ℝ) (c : ℝ) :
    av (fun x => Test.value c W (f x)) ≤ av (fun x => (f x - c)^2) / W^2 := by
  apply (Tensor.mono (fun x => Test.sq c W (f x))).trans_eq
  rw [av,av,← sum_div,div_right_comm]

theorem test_cost [Nonempty A] (f : A → ℝ) (c : ℝ) (hμ : 1 ≤ μ)
    (hw : 0 < W) {D V : ℝ} (hv : 2*V ≤ B*W^2) (hc : 4*μ*D^2 ≤ B*W^2)
    (hs : (av f-c)^2 ≤ 2*(μ+((k:ℝ)-μ)^2)*D^2)
    (hh : ∑ z : A × A, (f z.1-f z.2)^2 ≤ V * (Fintype.card A:ℝ)^2) :
    av (fun x => Test.value c W (f x)) ≤ 2*allowance B μ k := by
  have he := translate f (Replica.second f hh) c
  apply (test_av f c).trans
  apply le_trans _ (cost hμ hw (sq_nonneg D) hv hc (k:ℝ))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num)))

@[instance_reducible] def slotFintype (I : Type) [Fintype I] (n b : ℕ) : Fintype (I → Label n b) := inferInstance

theorem apply_outer (I : Type) [Fintype I] (h : Tilt.Bracket n b K)
    (H : Outer n b (Fintype.card I) L R g) (hl : log (1+ceiling n b) ≤ exp g)
    (D : Fintype (I → Label n b)) :
    let _ := D
    let f := (model I n b (raw_nn n b K) (raw_pos n b K)).F
    ∑ z : Pair I (Label n b), (f z.1 - f z.2)^2 ≤ block L R g 220 *
      (Fintype.card (I → Label n b):ℝ)^2 := by
  let E := slotFintype I n b
  have hd : D = E := Subsingleton.elim _ _
  rw [hd]
  exact Outer.finite (I := I) H (raw_nn n b K) (raw_pos n b K) (ceiling_nn n b)
    (raw_bound h) hl (raw_support h)

theorem test_array [Nonempty (Label n b)] (h : Tilt.Bracket n b K) (hμ : 1 ≤ μ)
    (hw : 0 < W) (hk : μ/2 ≤ k) (H : Outer n b k L R g)
    (hl : log (1+ceiling n b) ≤ exp g)
    (hv : 2*block L R g 220 ≤ B*W^2) (hc : 4*μ*(change n b μ)^2 ≤ B*W^2) :
    av (fun x => Test.value (origin n b K μ) W (array n b K k x)) ≤ 2*allowance B μ k := by
  have H' : Outer n b (Fintype.card (Fin k)) L R g := by rw [Fintype.card_fin];exact H
  have hh := apply_outer (Fin k) h H' hl inferInstance
  exact test_cost (array n b K k) (origin n b K μ) hμ hw hv hc
    (shift (b := b) h hμ hk) hh

theorem tails (hm : 1 ≤ μ) (hb : 4 ≤ B*μ) (hk : ¬ (μ/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*μ)) :
    1 ≤ allowance B μ k := by
  have hm' : 0 < μ := by linarith
  have hx : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith) hm'
  have hu : μ^2 ≤ 4*((k:ℝ)-μ)^2 := by
    by_cases h : μ/2 ≤ (k:ℝ)
    · have he := lt_of_not_ge (fun hh => hk ⟨h,hh⟩)
      nlinarith
    nlinarith
  unfold allowance
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu hx,mul_le_mul_of_nonneg_right hb hm'.le]
end Indexed

end Response.Zigzag.Replica
end
