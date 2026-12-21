module

public import Response.Zigzag.Strong
public import Response.Zigzag.Fall
public import Mathlib.Data.Nat.Choose.Vandermonde
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}

theorem falling (n x y b : ℕ) :
    n.descFactorial b * (n-x-y).descFactorial b ≤
      (n-x).descFactorial b * (n-y).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₀ (a : ℕ) : a * (a-x-y) ≤ (a-x)*(a-y) := by
      by_cases hx : x+y ≤ a
      · zify [show x ≤ a by omega,show y ≤ a by omega,show y ≤ a-x by omega]
        nlinarith
      rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (by omega)]
      omega
    have h1 := h₀ (n-b)
    rw [show n-b-x-y = n-x-y-b by omega,show n-b-x = n-x-b by omega,
      show n-b-y = n-y-b by omega] at h1
    simp only [Nat.descFactorial_succ]
    apply le_trans _ (le_of_eq (mul_mul_mul_comm _ _ _ _))
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul h1 ih

theorem joint_choose (n x y b : ℕ) :
    n.choose b * (n-x-y).choose b ≤ (n-x).choose b * (n-y).choose b := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos b))
  have h := falling n x y b
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
  linarith

theorem share_nn (n b j : ℕ) : 0 ≤ share n b j := by unfold share;positivity

theorem decreasing (b n : ℕ) {j s : ℕ} (h : j ≤ s) : share n b s ≤ share n b j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.choose_mono _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _))) (by positivity)

theorem convex (hb : b ≤ n) (u v : ℕ) :
    share n b (u+v) ≤ share n b u * share n b v := by
  have hn := Nat.choose_pos hb
  simp only [share,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,Nat.add_mul,← Nat.sub_sub]
  rw [div_mul_div_comm]
  have hp : 0 < (n.choose b : ℝ) := by positivity
  rw [div_le_div_iff₀ hp (by positivity)]
  have h := Nat.cast_le (α := ℝ) |>.mpr (joint_choose n (u*b) (v*b) b)
  simp only [Nat.cast_mul] at h
  linarith [mul_le_mul_of_nonneg_right h hp.le]

theorem chord (hb : b ≤ n) (s : ℕ) :
    share n b s ^ s ≤ chance n b s ^ 2 := by
  have hx (j) (hj : j ∈ range s) : share n b s ≤ share n b j * share n b (s-1-j) :=
    (decreasing b n (by have := mem_range.mp hj;omega : j+(s-1-j) ≤ s)).trans
      (convex hb _ _)
  have ht := prod_le_prod₀ (s := range s) (f := fun _ => share n b s)
    (g := fun j => share n b j * share n b (s-1-j)) (fun _ _ => share_nn _ _ _) hx
  rw [prod_const,card_range,prod_mul_distrib,prod_range_reflect] at ht
  rw [chance,sq]
  exact ht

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
variable {j u v s p N : ℕ}

theorem choose_top (s j : ℕ) (y : ℝ) :
    (s.choose j:ℝ) ≤ exp (s * exp (-y) + j*y) := by
  have hh : 0 < exp (-y) ^ j := by positivity
  apply le_of_mul_le_mul_right _ hh
  have hx : exp (s * exp (-y) + j*y) * exp (-y)^j = exp (s * exp (-y)) := by
    rw [← exp_natCast_mul,← exp_add]
    congr 1
    ring
  rw [hx,exp_natCast_mul]
  by_cases hj : j ≤ s
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) (add_one_le_exp (exp (-y))) s)
    rw [add_pow]
    apply le_trans _ (single_le_sum (f := fun k => exp (-y)^k * 1^(s-k) * (s.choose k:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj)))
    simp [mul_comm]
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),le_of_lt (exp_pos _)]

theorem choose_low {y : ℝ} (hj : j ≤ N) (hy : (j:ℝ)*exp y ≤ N) :
    exp (j*y) ≤ N.choose j := by
  rw [exp_natCast_mul]
  by_cases hh : j = 0
  · simp [hh]
  have hp : 0 < (j:ℝ)^j := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hy j).trans
  have he := choose_ratio N j j hj
  rw [Nat.choose_self,mul_one] at he
  exact_mod_cast he

theorem choose_drop' {y : ℝ} (hx : (s:ℝ) ≤ N * exp y) (hs : s ≤ N) (j : ℕ) :
    (s.choose j:ℝ) ≤ N.choose j * exp (j*y) := by
  by_cases hn : N = 0
  · have h : s = 0 := by omega
    cases j <;> simp [h,hn]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^j by positivity)
  have he : (N:ℝ)^j*s.choose j ≤ (s:ℝ)^j*N.choose j := by
    exact_mod_cast choose_ratio N s j hs
  apply he.trans
  rw [exp_natCast_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx j)
    (Nat.cast_nonneg (α := ℝ) (N.choose j)))
  rw [mul_pow]
  exact le_of_eq (by ring)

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
variable {j u v s p N : ℕ}

structure Rate (x y : ℝ) : Prop where
  nn : 0 ≤ x
  cap : x ≤ exp y

variable {x y z u' v' : ℝ}

theorem Rate.mul (hx : Rate x y) (hz : Rate z u') : Rate (x*z) (y+u') := by
  exact ⟨mul_nonneg hx.nn hz.nn,(mul_le_mul hx.cap hz.cap hz.nn (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩

theorem Rate.div (hx : Rate x y) (hz : exp u' ≤ z) : Rate (x/z) (y-u') := by
  have he := (exp_pos _).trans_le hz
  refine ⟨div_nonneg hx.nn he.le,?_⟩
  rw [exp_sub]
  exact (div_le_div_of_nonneg_right hx.cap he.le).trans
    (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hz)

theorem Rate.pow (hx : Rate x y) (k : ℕ) : Rate (x^k) (k*y) := by
  refine ⟨pow_nonneg hx.nn k,?_⟩
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hx.nn hx.cap _

theorem Rate.weak (hx : Rate x y) (h : y ≤ z) : Rate x z :=
  ⟨hx.nn,hx.cap.trans (exp_le_exp.mpr h)⟩

theorem Rate.exponential (x : ℝ) : Rate (Real.exp x) x := ⟨(exp_pos _).le,le_rfl⟩

theorem Rate.c (s j : ℕ) (y : ℝ) : Rate (s.choose j) (s*Real.exp (-y)+j*y) :=
  ⟨by positivity,choose_top s j y⟩

def mass (N n b s : ℕ) := N.choose s * chance n b s

theorem mass_low (hb : b ≤ n) (hj : j ≤ N)
    (hy : (j:ℝ)*exp y ≤ N) (hz : exp (2*z) ≤ share n b j) :
    exp (j*(y+z)) ≤ mass N n b j := by
  have hh : exp (j*z) ≤ chance n b j := by
    apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => share_nn _ _ _)
    rw [← exp_natCast_mul,show (2:ℕ)*(j*z) = (j:ℝ)*(2*z) by push_cast;ring,exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le hz j).trans (chord hb j)
  rw [mul_add,exp_add]
  exact mul_le_mul (choose_low hj hy) hh (exp_pos _).le (by positivity)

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
variable {j u v s p N : ℕ}

def block (L R g i : ℝ) := exp (L-R+i*g)

structure Params (n b N p : ℕ) (L R g : ℝ) : Prop where
  hn : 0 < n
  hb : b ≤ n
  high : 1000 ≤ g
  small : 1000*g ≤ R
  gap : 5*R ≤ 2*L
  actual : exp L = n
  slots : exp (L+R) = N
  scale : 1000*L ≤ exp g
  size : (b:ℝ) ≤ exp g
  zone : p ≤ n
  width : 2*(p*b+b) ≤ n
  low : exp (-20*L) ≤ mass N n b p

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem lg : 1000000 ≤ L := by linarith [P.high,P.small,P.gap]
theorem positive : 0 < R := by linarith [P.high,P.small]
theorem many : n ≤ N := by
  have hh : (n:ℝ) ≤ N := by
    rw [← P.actual,← P.slots,exp_le_exp]
    linarith [P.positive]
  exact_mod_cast hh

theorem logn : Rate (n:ℝ) L := ⟨by positivity,P.actual.ge⟩
theorem logN : Rate (N:ℝ) (L+R) := ⟨by positivity,P.slots.ge⟩
theorem root : Rate (b:ℝ) g := ⟨by positivity,P.size⟩

theorem tiny {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1000000) : Rate x g :=
  ⟨h,by linarith [P.scale,P.lg]⟩

theorem early {y : ℝ} (hy : 0 ≤ y) (hz : y ≤ 1000*L) : Rate y g :=
  ⟨hy,hz.trans P.scale⟩

theorem local_low (hj : j ≤ p) {z : ℝ} (hz : exp (2*z) ≤ share n b j) :
    exp (j*(R+z)) ≤ mass N n b j := by
  have hh := hj.trans P.zone
  apply mass_low P.hb (hh.trans P.many) _ hz
  rw [← P.slots,exp_add,P.actual]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (exp_pos _).le

theorem qrate (hj : (j:ℝ) ≤ exp (L-5*g)) :
    ((j:ℝ)+1)*b^2/n ≤ exp (-2*g) := by
  have h1 : Rate ((j:ℝ)+1) (L-4*g) := by
    refine ⟨by positivity,?_⟩
    have ht : exp (L-5*g) ≥ 1 := one_le_exp_iff.mpr (by linarith [P.small,P.gap,P.high])
    rw [show L-4*g = L-5*g + g by ring,exp_add]
    nlinarith [add_one_le_exp g, P.high]
  exact (((h1.mul (P.root.pow 2)).div P.actual.le).weak (by push_cast;linarith)).cap

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem fresh_rate (hj : j ≤ p) : 1-((j:ℝ)+1)*b^2/n ≤ share n b j := by
  have ht : j*b+b ≤ n := by
    have hh := Nat.mul_le_mul_right b hj
    have := P.width
    omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast P.hn
  have hh := choose_lower P.hn (m := n-j*b) (by omega) P.hb
  rw [Nat.sub_sub,Nat.cast_sub ht,Nat.cast_add,Nat.cast_mul] at hh
  rw [share,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  apply le_trans _ hh
  have hv : -2 ≤ -((j:ℝ)*b+b)/n := by
    rw [le_div_iff₀ hn]
    linarith [show (j:ℝ)*b+b ≤ n by exact_mod_cast ht]
  rw [show ((n:ℝ)-(j*b+b))/n = 1+(-((j:ℝ)*b+b)/n) by field_simp;ring]
  apply le_trans _ (one_add_mul_le_pow hv b)
  exact le_of_eq (by ring)

theorem fresh_exp (hj : j ≤ p) (hu : (j:ℝ) ≤ exp (L-5*g)) :
    exp (-2*(((j:ℝ)+1)*b^2/n)) ≤ share n b j := by
  let y := ((j:ℝ)+1)*b^2/n
  have he : y ≤ 1/2 := by
    apply (P.qrate hu).trans
    rw [neg_mul,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [P.high,add_one_le_exp (2*g)])
  apply le_trans _ (P.fresh_rate hj)
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (2*y)) (show 0 ≤ 1-y by linarith)
  change 1 ≤ (1-y)*exp (2*y)
  exact le_trans (by nlinarith [show 0 ≤ y by unfold y;positivity]) hh

theorem break_point (hj : j ≤ p) (hz : share n b j ≤ exp (40*g-2*R)) :
    exp (L-5*g) ≤ j := by
  by_contra! hv
  have hh := (P.fresh_exp hj hv.le).trans hz
  rw [exp_le_exp] at hh
  linarith [P.qrate hv.le,exp_le_one_iff.mpr
    (by linarith [P.high] : -2*g ≤ 0),P.high,P.small]

end Params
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
variable {j u v s p N : ℕ}

theorem nonneg_mass (N n b j : ℕ) : 0 ≤ mass N n b j :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => share_nn _ _ _)

theorem recurrence (N n b j : ℕ) :
    mass N n b (j+1)*((j:ℝ)+1) = mass N n b j*((N-j:ℕ):ℝ)*share n b j := by
  have ht := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ht
  unfold mass chance
  rw [prod_range_succ]
  linarith only [congrArg (fun x : ℝ => x*((∏ i ∈ range j, share n b i)*share n b j)) ht]

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem edge_step (hj : j ≤ p) (hz : share n b j ≤ exp (40*g-2*R)) :
    mass N n b (j+1)*exp (R-45*g) ≤ mass N n b j := by
  have he := P.break_point hj hz
  have hn : Rate ((N-j:ℕ):ℝ) (L+R) := ⟨by positivity,by
    rw [P.slots];exact_mod_cast Nat.sub_le N j⟩
  have hh : ((N-j:ℕ):ℝ) * share n b j * exp (R-45*g) ≤ j+1 :=
    (((hn.mul ⟨share_nn _ _ _,hz⟩).mul (Rate.exponential _)).weak
      (show _ ≤ L-5*g by linarith)).cap.trans (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
  rw [mul_right_comm,recurrence]
  linarith only [mul_le_mul_of_nonneg_left hh (nonneg_mass N n b j)]

theorem edge (hj : j ≤ p) (hz : share n b j ≤ exp (40*g-2*R)) :
    exp (((p:ℝ)-j)*(R-45*g)-20*L) ≤ mass N n b j := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using P.low
  | @of_succ k hk ih =>
    have hh := ih ((decreasing b n (Nat.le_succ k)).trans hz)
    apply le_trans _ (P.edge_step (Nat.le_of_succ_le hk) hz)
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [← exp_add]
    push_cast
    exact le_of_eq (congrArg exp (by ring))

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem early_mass (hj : j ≤ p) (hu : (j:ℝ) ≤ exp (L-5*g)) {y : ℝ}
    (hy : (j:ℝ) * exp y ≤ n) :
    exp (j*(R+y-1)) ≤ mass N n b j := by
  have hh : exp (2*(-1)) ≤ share n b j := by
    apply le_trans _ (P.fresh_exp hj hu)
    rw [exp_le_exp]
    linarith [P.qrate hu,exp_le_one_iff.mpr (by linarith [P.high] : -2*g ≤ 0)]
  rw [sub_eq_add_neg]
  apply mass_low P.hb (hj.trans (P.zone.trans P.many)) _ hh
  rw [add_comm R y,exp_add,← mul_assoc,← P.slots,exp_add L,P.actual]
  exact mul_le_mul_of_nonneg_right hy (exp_pos _).le

theorem coarse {t : ℕ} (hj : j ≤ p) (hs : s ≤ p) (ht : t ≤ p)
    (hu : block L R g 10 ≤ j) (hz : exp (40*g-2*R) ≤ share n b j) :
    Rate ((s.choose j:ℝ)*t.choose j/mass N n b j) (-5*g*j) := by
  have he (y : ℝ) (hy : (n:ℝ)*exp (-y) ≤ j) :
      Rate ((s.choose j:ℝ)*t.choose j) (2*j*(1+y)) := by
    have hc (z : ℕ) (h : z ≤ p) : z * exp (-y) ≤ j :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans P.zone) (exp_pos _).le).trans hy
    exact ((Rate.c _ _ y).mul (Rate.c _ _ y)).weak (by linarith [hc s hs,hc t ht])
  by_cases hh : (j:ℝ) ≤ exp (L-5*g)
  · let y := L-log j
    have hp : 0 < (j:ℝ) := (exp_pos _).trans_le hu
    have hn : (n:ℝ)*exp (-y) = j := by rw [← P.actual,← exp_add];unfold y;ring_nf;exact exp_log hp
    have hq : (j:ℝ)*exp y = n := by
      unfold y
      rw [exp_sub,exp_log hp,mul_div_cancel₀ _ hp.ne',P.actual]
    have hm : y ≤ R-10*g := by
      have := (le_log_iff_exp_le hp).mpr hu
      unfold y
      linarith
    exact ((he y hn.le).div (P.early_mass hj hh hq.le)).weak
      (by nlinarith [mul_le_mul_of_nonneg_right hm hp.le,P.high])
  have hy : (n:ℝ)*exp (-(5*g)) ≤ j := by
    rw [← P.actual,← exp_add,← sub_eq_add_neg];exact (lt_of_not_ge hh).le
  have hs' := P.local_low hj (z := 20*g-R) (by rwa [show 2*(20*g-R)=40*g-2*R by ring])
  exact ((he _ hy).div hs').weak (by nlinarith [P.high])

end Params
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
variable {j u v s p N : ℕ}
theorem improve {m s : ℕ} (hm : m ≤ s) (hs : s ≤ N) (hn : 0 < N)
    {x : ℝ} (hx : (N:ℝ) ≤ ((N-s:ℕ):ℝ)*exp x) :
    ((N.choose m:ℝ) * N.choose (s-m)) ≤ N.choose s * (s.choose m:ℝ) * exp (((s-m:ℕ):ℝ)*x) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := N) hm)
  simp only [Nat.cast_mul] at he
  have ht := choose_lower hn (m := N-m) (b := s-m) (by omega) (by omega)
  rw [Nat.sub_sub,Nat.add_sub_of_le hm] at ht
  have hh : exp (-x) ≤ ((N-s:ℕ):ℝ)/N := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
    exact hx
  have hd := (pow_le_pow_left₀ (exp_pos _).le hh (s-m)).trans ht
  have hw : 0 < N.choose (s-m) := Nat.choose_pos (by omega)
  rw [← exp_natCast_mul,mul_neg,exp_neg,inv_eq_one_div,
    div_le_div_iff₀ (exp_pos _) (by positivity),one_mul] at hd
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem slots_pos : 0 < N := P.hn.trans_le P.many

theorem repeated (hs : s ≤ p) : (N:ℝ) ≤ ((N-s:ℕ):ℝ)*exp (2*exp (-R)) := by
  have he : (N:ℝ)*exp (-R) = n := by
    rw [← P.slots,← exp_add];ring_nf;exact P.actual
  have hh : 2*(n:ℝ) ≤ N := by
    rw [← P.slots,exp_add,P.actual,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [P.high,P.small,add_one_le_exp R]) (by positivity)
  have ht := hs.trans P.zone
  have ht' : 2*(s:ℝ) ≤ N := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num : (0:ℝ) ≤ 2)).trans hh
  have hu := mul_le_mul_of_nonneg_right ht' (exp_pos (-R)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  rw [Nat.cast_sub (ht.trans P.many)]
  linarith [show (s:ℝ) ≤ n by exact_mod_cast ht]

theorem inflate (hj : j ≤ s) (hs : s ≤ p) :
    (N.choose j : ℝ) * N.choose (s-j) ≤ N.choose s * (s.choose j:ℝ) * exp (2*block L R g 0) := by
  apply (improve hj (hs.trans (P.zone.trans P.many)) P.slots_pos (P.repeated hs)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,block,zero_mul,add_zero,exp_sub,P.actual,exp_neg,div_eq_mul_inv]
  have ht : ((s-j:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (hs.trans P.zone)
  have he := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (exp_pos R).le)
  linarith

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem coupled {l t q : ℕ} {u : ℝ} (hl : l ≤ N)
    (hj : j ≤ s) (hs : s ≤ p) (ht : t ≤ p) (hq : j+q ≤ t)
    (h : ((N-l).choose q:ℝ) * l.choose (t-j-q) ≤ N.choose (t-j) * exp u) :
    (catalogue N l s t j q:ℝ) * N.choose j ≤
      N.choose s * (N.choose t:ℝ) * (s.choose j * (t.choose j:ℝ)) *
      exp (4*block L R g 0 - (N-l:ℕ)*((j:ℝ)/N) + u) := by
  have hn := P.slots_pos
  have hd : (l:ℝ) ≤ N * exp (-((N-l:ℕ):ℝ)/N) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-((N-l:ℕ):ℝ)/N))
      (show 0 ≤ (N:ℝ) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity),Nat.cast_sub hl] at hh
    rw [Nat.cast_sub hl]
    linarith
  have h1 := choose_drop' hd hl j
  have h2 := P.inflate hj hs
  have h3 := P.inflate (by omega : j ≤ t) ht
  simp only [catalogue,Nat.cast_mul]
  have hm := mul_le_mul (mul_le_mul h1
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (N.choose (s-j)))) (by positivity)
    (by positivity)) le_rfl (Nat.cast_nonneg (N.choose j)) (by positivity)
  apply hm.trans
  rw [show 4*block L R g 0 - (↑(N-l:ℕ):ℝ)*(j/N) + u =
        2*block L R g 0 + 2*block L R g 0 + (j*(-((N-l:ℕ):ℝ)/N)+u) by ring,
    exp_add,exp_add,exp_add]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity))
    (show 0 ≤ exp (j*(-((N-l:ℕ):ℝ)/N)) * exp u by positivity)
  convert hh using 1 <;> ring

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}

theorem private_cost {l m q : ℕ} (hl : l ≤ N) (hq : q ≤ m) :
    ((N-l).choose q:ℝ) * l.choose (m-q) ≤ N.choose m * exp 0 := by
  have hh : (N-l).choose q * l.choose (m-q) ≤ N.choose m := by
    have he := Nat.add_choose_eq (N-l) l m
    rw [Nat.sub_add_cancel hl] at he
    rw [he]
    exact single_le_sum (f := fun z : ℕ × ℕ => (N-l).choose z.1 * l.choose z.2)
      (fun _ _ => Nat.zero_le _) (show (q,m-q) ∈ antidiagonal m from mem_antidiagonal.mpr (Nat.add_sub_of_le hq))
  rw [exp_zero,mul_one];exact_mod_cast hh

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem private_rate {l m q : ℕ} {v : ℝ} (hl : l ≤ N) (hq : q ≤ m) (hm : m ≤ p)
    (hv : ((N-l:ℕ):ℝ) ≤ N*exp v) :
    ((N-l).choose q:ℝ) * l.choose (m-q) ≤
      N.choose m * exp (2*block L R g 0 + m*g + q*v) := by
  have hh := choose_drop' hv (Nat.sub_le _ _) q
  have ht : (l.choose (m-q):ℝ) ≤ N.choose (m-q) := by exact_mod_cast Nat.choose_mono _ hl
  have he : (m.choose q:ℝ) ≤ exp (m*g) := by
    rw [exp_natCast_mul]
    apply le_trans (b := (2:ℝ)^m)
    · exact_mod_cast Nat.choose_le_two_pow m q
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp g,P.high]) _
  apply (mul_le_mul hh ht (by positivity) (by positivity)).trans
  have h₁ := P.inflate hq hm
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (N.choose m)))
    (exp_pos (2*block L R g 0)).le
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (exp_pos (q*v)).le
  rw [exp_add,exp_add]
  convert h₃ using 1 <;> ring

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}

theorem chance_nn (n b j : ℕ) : 0 ≤ chance n b j :=
  prod_nonneg fun _ _ => share_nn _ _ _

theorem bump_nn (n b p s t j q : ℕ) :
    0 ≤ bump (s+(t-j-q)-p) (t-j-q) (price n b (s-j)) := by
  exact le_min zero_le_one (by unfold price;positivity)

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem upper_bound {l t q : ℕ} {u Z B M : ℝ} (hl : l ≤ N)
    (hj : j ≤ s) (hs : s ≤ p) (ht : t ≤ p) (hq : j+q ≤ t)
    (h : ((N-l).choose q:ℝ) * l.choose (t-j-q) ≤ N.choose (t-j) * exp u)
    (hw : ∀ s, 0 ≤ w s) (hZ : 0 < Z)
    (hB : ∀ s ≤ p, w s * mass N n b s / Z ≤ exp B)
    (hM : (s.choose j:ℝ) * t.choose j / mass N n b j *
        bump (s+(t-j-q)-p) (t-j-q) (price n b (s-j)) ≤ exp M) :
    upper N l n b p s t j q w Z ≤
      exp (4*block L R g 0 - (N-l:ℕ)*((j:ℝ)/N) + u + 2*B + M) := by
  let C := bump (s+(t-j-q)-p) (t-j-q) (price n b (s-j))
  have hc : 0 ≤ C := bump_nn _ _ _ _ _ _ _
  have hn := P.coupled hl hj hs ht hq h
  have hh (s) : 0 ≤ w s * mass N n b s / Z :=
    div_nonneg (mul_nonneg (hw _) (nonneg_mass _ _ _ _)) hZ.le
  have hk := mul_le_mul (hB s hs) (hB t ht) (hh t) (exp_pos _).le
  have h₀ : 0 < (N.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (hj.trans (hs.trans (P.zone.trans P.many)))
  have hp : 0 < chance n b j := by
    apply chance_pos P.hb
    have := Nat.mul_le_mul_right b (hj.trans hs)
    have := P.width
    omega
  have ha := mul_le_mul hk hM
    (mul_nonneg (div_nonneg (by positivity) (nonneg_mass _ _ _ _)) hc)
    (mul_nonneg (exp_pos _).le (exp_pos _).le)
  rw [exp_add,exp_add,mul_assoc (exp _) (exp _),two_mul B,exp_add B B]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
  have he := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ w s*w t*chance n b s*chance n b t*C by
      have := hw s;have := hw t;have := chance_nn n b s;have := chance_nn n b t;positivity)
  change (catalogue _ _ _ _ _ _:ℝ) * _ *
      (chance n b s * chance n b t * (C / chance n b j)) ≤ _
  unfold mass
  field_simp
  unfold C at he ⊢
  convert he using 1 <;> ring

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem price_rate {d : ℕ} {z : ℝ} (hd : (d:ℝ) ≤ n * exp (-z)) (hx : 1 ≤ n * exp (-z)) :
    Rate (price n b d) (4*g-z) := by
  have hn : Rate ((d:ℝ)+1) (L-z+g) := by
    refine ⟨by positivity,?_⟩
    rw [exp_add,sub_eq_add_neg,exp_add,P.actual]
    nlinarith [P.high,add_one_le_exp g]
  have he := ((P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (P.root.pow 2)).mul hn
  exact (he.div P.actual.le).weak (by push_cast;linarith)

theorem bump_rate {d m h : ℕ} {z : ℝ} (hd : (d:ℝ) ≤ n * exp (-z)) (hx : 1 ≤ n * exp (-z)) :
    Rate (bump m h (price n b d)) (h*g + m*(4*g-z)) := by
  have hh : Rate (h.choose m) (h*g) := by
    refine ⟨by positivity,?_⟩
    rw [exp_natCast_mul]
    apply le_trans (b := (2:ℝ)^h)
    · exact_mod_cast Nat.choose_le_two_pow h m
    exact pow_le_pow_left₀ (by norm_num) (by linarith [P.high,add_one_le_exp g]) _
  have hu := hh.mul ((P.price_rate hd hx).pow m)
  exact ⟨le_min zero_le_one hu.nn,(min_le_right _ _).trans hu.cap⟩

theorem arm (hj : j ≤ s) (hs : s ≤ p) (z : ℝ) :
    Rate (s.choose j) (n * exp (-z) + ((s:ℝ)-j)*z) := by
  rw [← Nat.choose_symm hj]
  apply (Rate.c _ _ z).weak
  rw [Nat.cast_sub hj]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.trans P.zone)
    (exp_pos _).le) le_rfl

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem late {t q : ℕ} (hj : j ≤ s) (hs : s ≤ p) (ht : t ≤ p) (hq : j+q ≤ t)
    (hz : share n b j ≤ exp (40*g-2*R)) {z : ℝ} (hz₀ : 0 ≤ z)
    (hx : (p:ℝ)-j ≤ n*exp (-z)) (hx' : 1 ≤ n*exp (-z)) :
    Rate ((s.choose j:ℝ)*t.choose j/mass N n b j *
        bump (s+(t-j-q)-p) (t-j-q) (price n b (s-j)))
      (2*n*exp (-z)+((p:ℝ)-j)*(z+50*g-R)+q*z+20*L) := by
  have hh : ((s-j:ℕ):ℝ) ≤ n*exp (-z) := by
    rw [Nat.cast_sub hj]
    exact (sub_le_sub (by exact_mod_cast hs : (s:ℝ) ≤ p) le_rfl).trans hx
  have he := ((P.arm hj hs z).mul (P.arm (by omega : j ≤ t) ht z)).div
    (P.edge (hj.trans hs) hz)
  apply (he.mul (P.bump_rate hh hx')).weak
  let m := ((s+(t-j-q)-p:ℕ):ℝ)
  have hm : (s:ℝ)+(t:ℝ)-j-q-p ≤ m := by
    have hh : s+t ≤ s+(t-j-q)-p + p+j+q := by omega
    have ht' := (Nat.cast_le (α := ℝ)).mpr hh
    simp only [Nat.cast_add] at ht'
    unfold m
    linarith
  have hu : m ≤ (p:ℝ)-j := by
    unfold m
    rw [← Nat.cast_sub (hj.trans hs)]
    exact_mod_cast (show s+(t-j-q)-p ≤ p-j by omega)
  have hv : ((t-j-q:ℕ):ℝ) ≤ (p:ℝ)-j := by
    rw [← Nat.cast_sub (hj.trans hs)]
    exact_mod_cast (show t-j-q ≤ p-j by omega)
  unfold m at hm hu
  have hg : 0 ≤ g := by linarith [P.high]
  linarith only [mul_le_mul_of_nonneg_right hm hz₀,mul_le_mul_of_nonneg_right hu hg,
    mul_le_mul_of_nonneg_right hv hg]

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem scaleGap {a c : ℝ} (h : a+2 ≤ c) :
    100000 * block L R g a ≤ block L R g c := by
  have hh : 100000 ≤ exp g := by linarith [P.scale,P.lg]
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ block L R g a from (exp_pos _).le)).trans
  unfold block
  rw [← exp_add,exp_le_exp]
  nlinarith [P.high]

theorem spare {a : ℝ} (h : 0 ≤ a) : 1000*L ≤ block L R g a := by
  apply P.scale.trans
  rw [block,exp_le_exp]
  nlinarith [P.high,P.small,P.gap]

theorem private_gain {l : ℕ} (h : (n:ℝ)*exp (200*g) ≤ ((N-l:ℕ):ℝ)) :
    exp (200*g-R) ≤ ((N-l:ℕ):ℝ)/N := by
  have hn := P.slots_pos
  rw [le_div_iff₀ (by positivity),← P.slots,← exp_add,show 200*g-R+(L+R)=L+200*g by ring,
    exp_add,P.actual]
  exact h

theorem divisor {D : ℝ} (hD : exp (200*g-R) ≤ D) (hm : D ≤ 1) (hj : j ≤ p)
    (hz : share n b j ≤ exp (40*g-2*R)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ R-190*g ∧ D ≤ exp (10*g-z) ∧
      (p:ℝ)-j ≤ n*exp (-z) ∧ 1 ≤ n*exp (-z) ∧
      n*exp (-z) ≤ ((p:ℝ)-j) + D*j/10 := by
  have hp := P.break_point hj hz
  have hd : 0 < D := (exp_pos _).trans_le hD
  let x := max ((p:ℝ)-j) (D * exp (L-10*g))
  have hx : block L R g 190 ≤ x := by
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right hD (exp_pos _).le)
    rw [← exp_add,block,exp_le_exp]
    linarith
  have h1 : 1 ≤ x := by linarith [P.lg,P.spare (a := 190) (by norm_num)]
  have he : x ≤ n := by
    apply max_le
    · exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast P.zone)
    apply (mul_le_of_le_one_left (exp_pos _).le hm).trans
    rw [← P.actual,exp_le_exp]
    linarith [P.high]
  have hx' : 0 < x := by linarith
  refine ⟨L-log x,?_,?_,?_,?_⟩
  · rw [sub_nonneg,log_le_iff_le_exp hx',P.actual];exact he
  · have := (le_log_iff_exp_le hx').mpr hx
    linarith
  · rw [show 10*g-(L-log x)=log x-(L-10*g) by ring,exp_sub,exp_log hx',
      le_div_iff₀ (exp_pos _)]
    exact le_max_right _ _
  rw [← P.actual,← exp_add,show L+ -(L-log x)=log x by ring,exp_log hx']
  refine ⟨le_max_left _ _,h1,max_le (le_add_of_nonneg_right (by positivity)) ?_⟩
  have hh : exp (L-10*g) ≤ j/10 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
    apply le_trans _ hp
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 10 ≤ exp g by linarith [P.high,add_one_le_exp g]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [P.high]
  have hv : (j:ℝ) ≤ p := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_left hh hd.le]

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem envelope_ok {l r : ℕ} {Z : ℝ} (hl : l ≤ N)
    (hk : (n:ℝ)*exp (200*g) ≤ ((N-l:ℕ):ℝ)) (hr : block L R g 170 ≤ r)
    (hw : ∀ s, 0 ≤ w s) (hZ : 0 < Z)
    (hB : ∀ s ≤ p, w s * mass N n b s / Z ≤ exp (block L R g 150)) :
    envelope N l n b p r w Z (exp (-block L R g 160)) := by
  intro s t j q hf hj
  obtain ⟨hs,ht,hjs,hq,_,_⟩ := hf
  have hh : block L R g 170 ≤ j := hr.trans (by exact_mod_cast hj.le)
  have he := P.scaleGap (a := 0) (c := 150) (by norm_num)
  have he' := P.scaleGap (a := 150) (c := 160) (by norm_num)
  have ht' := P.scaleGap (a := 160) (c := 170) (by norm_num)
  have hp := P.spare (a := 0) (by norm_num)
  have h1 := P.lg
  have h0 := P.high
  by_cases hx : exp (40*g-2*R) ≤ share n b j
  · have hy := P.coarse (hjs.trans hs) hs ht
      ((le_trans (show block L R g 10 ≤ block L R g 170 from
       exp_le_exp.mpr (by linarith)) hh)) hx
    have hu := bump_nn n b p s t j q
    apply (P.upper_bound hl hjs hs ht hq (private_cost hl (by omega)) hw hZ hB
      (hy.mul (show Rate (bump _ _ (price _ _ _)) 0 from
        ⟨hu,by rw [exp_zero];exact min_le_left _ _⟩)).cap).trans
    apply exp_le_exp.mpr
    have hv : 0 ≤ ((N-l:ℕ):ℝ)*((j:ℝ)/N) := by positivity
    linarith [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) j)]
  let D := ((N-l:ℕ):ℝ)/N
  have hn := P.slots_pos
  have hd : D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le N l)
  have hs' := P.private_gain hk
  have hg : block L R g 195 ≤ D*j := by
    apply le_trans _ (mul_le_mul hs' (P.break_point (hjs.trans hs) (le_of_not_ge hx))
      (exp_pos _).le (by positivity))
    rw [← exp_add,block,exp_le_exp]
    linarith
  obtain ⟨z,hz,hz',hv,ha,hb,hc⟩ :=
    P.divisor hs' hd (hjs.trans hs) (le_of_not_ge hx)
  have hy := P.late hjs hs ht hq (le_of_not_ge hx) hz ha hb
  have hw' : ((N-l:ℕ):ℝ) ≤ N*exp (10*g-z) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hv
  apply (P.upper_bound hl hjs hs ht hq
    (P.private_rate hl (by omega) ((Nat.sub_le _ _).trans ht) hw') hw hZ hB hy.cap).trans
  apply exp_le_exp.mpr
  rw [show ((N-l:ℕ):ℝ)*((j:ℝ)/N)=D*j by unfold D;ring,Nat.cast_sub (by omega : j ≤ t)]
  have hjp : (j:ℝ) ≤ p := by exact_mod_cast hjs.trans hs
  have htp : (t:ℝ) ≤ p := by exact_mod_cast ht
  have hqp : (q:ℝ) ≤ p-j := by
    have htq : (j:ℝ)+q ≤ p := by exact_mod_cast hq.trans ht
    linarith
  have hgp : 0 ≤ g := by linarith
  change n*exp (-z) ≤ ((p:ℝ)-j)+D*j/10 at hc
  have hi := P.scaleGap (a := 170) (c := 195) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hjp),
    mul_le_mul_of_nonneg_right htp hgp,mul_le_mul_of_nonneg_right hqp hgp,
    mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hjp),hjp,he,he',ht',hp,h1,hi,hg,hc]

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}

def grain (L R g i : ℝ) := exp (L-2*R+i*g)

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem early_price (hj : j ≤ p) (hu : (j:ℝ) ≤ block L R g 10) :
    exp (-grain L R g 25) ≤ chance n b j := by
  have hh : (j:ℝ) ≤ exp (L-5*g) :=
    hu.trans (exp_le_exp.mpr (by linarith [P.high,P.small]))
  have hv := P.fresh_exp hj hh
  have he : exp (-2*(((j:ℝ)+1)*b^2/n))^j ≤ chance n b j := by
    unfold chance
    apply le_trans _ (prod_le_prod₀ (s := range j) (f := fun _ => exp (-2*(((j:ℝ)+1)*b^2/n)))
      (g := share n b) (fun _ _ => (exp_pos _).le) (fun i hi =>
        hv.trans (decreasing b n (mem_range.mp hi).le)))
    rw [prod_const,card_range]
  apply le_trans _ he
  rw [← exp_natCast_mul,exp_le_exp]
  have h₁ : Rate (j:ℝ) (L-R+10*g) := ⟨by positivity,hu⟩
  have h₂ : Rate ((j:ℝ)+1) (L-R+11*g) := by
    refine ⟨by positivity,?_⟩
    rw [show L-R+11*g=L-R+10*g+g by ring,exp_add]
    have ht : 1 ≤ exp (L-R+10*g) := one_le_exp_iff.mpr (by linarith [P.high,P.gap,P.small])
    nlinarith [h₁.cap, P.high,add_one_le_exp g]
  have hp := ((P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul h₁).mul
    ((h₂.mul (P.root.pow 2)).div P.actual.le)
  have hc : 2*j*(((j:ℝ)+1)*b^2/n) ≤ grain L R g 25 :=
    (hp.weak (by push_cast;linarith [P.high])).cap
  linarith

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem late_price {a : ℕ} (hj : j ≤ s) (hs : s ≤ p)
    (hu : block L R g 80 ≤ (p:ℝ)-s) (ha : a*L ≤ block L R g 80)
    (hz : share n b j ≤ exp (40*g-2*R)) :
    (s.choose j:ℝ)*s.choose j/mass N n b j * premium n b a (s-j) ≤ 1 := by
  let z := L - log ((p:ℝ)-j)
  have he : block L R g 80 ≤ (p:ℝ)-j := by
    linarith [show (j:ℝ) ≤ s by exact_mod_cast hj]
  have hl := P.spare (a := 80) (by norm_num)
  have hn := P.lg
  have hp : 0 < (p:ℝ)-j := by linarith
  have hx : (n:ℝ) * exp (-z) = (p:ℝ)-j := by
    rw [← P.actual,← exp_add,show L+ -z=log ((p:ℝ)-j) by unfold z;ring,exp_log hp]
  have h0 : 0 ≤ z := sub_nonneg.mpr ((log_le_iff_le_exp hp).mpr
    (by rw [P.actual]; linarith [show (p:ℝ) ≤ n by exact_mod_cast P.zone]))
  have h1 : z ≤ R-80*g := by
    unfold z
    linarith [(le_log_iff_exp_le hp).mpr he]
  have hh : ((s-j:ℕ):ℝ) ≤ n*exp (-z) := by
    rw [hx,Nat.cast_sub hj]
    linarith [show (s:ℝ) ≤ p by exact_mod_cast hs]
  have hv := (P.arm hj hs z).mul (P.arm hj hs z)
  have hy := (hv.div (P.edge (hj.trans hs) hz)).mul
    (P.bump_rate (m := (s-j-a)) (h := s-j) hh (by rw [hx];linarith))
  apply hy.cap.trans
  rw [exp_le_one_iff]
  have h2 : (s:ℝ)-j-a ≤ ((s-j-a:ℕ):ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr (show s ≤ s-j-a+a+j by omega)
    simp only [Nat.cast_add] at this
    linarith
  have h3 : ((s-j-a:ℕ):ℝ) ≤ (p:ℝ)-j := by
    rw [← Nat.cast_sub (hj.trans hs)]
    exact_mod_cast (show s-j-a ≤ p-j by omega)
  have ht : (s:ℝ) ≤ p := by exact_mod_cast hs
  have hg : 0 ≤ g := by linarith [P.high]
  rw [hx,Nat.cast_sub hj]
  linarith only [mul_le_mul_of_nonneg_right h2 h0,mul_le_mul_of_nonneg_right h3 hg,
    mul_le_mul_of_nonneg_right ht h0,mul_le_mul_of_nonneg_right ht hg,
    mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_right P.high hp.le,
    mul_le_mul_of_nonneg_left (show z ≤ L by linarith [P.gap]) (Nat.cast_nonneg (α := ℝ) a),
    ha,he,hl,hn,hp]

end Params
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
variable {j u v s p N : ℕ}

def contribution (N n b a s j : ℕ) :=
  s.choose j * ((N-s).choose (s-j):ℝ) * charge n b a s j

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem piece_upper {a : ℕ} (hj : j ≤ s) (hs : s ≤ p) :
    contribution N n b a s j ≤
      N.choose s * ((s.choose j:ℝ)*s.choose j/mass N n b j * premium n b a (s-j)) := by
  have hn : 0 < (N.choose j : ℝ) :=
    by exact_mod_cast Nat.choose_pos (hj.trans (hs.trans (P.zone.trans P.many)))
  have hp := chance_pos P.hb j (by
    have := Nat.mul_le_mul_right b (hj.trans hs)
    have := P.width
    omega)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := N) hj)
  simp only [Nat.cast_mul] at he
  have hu : ((N-s).choose (s-j):ℝ)*N.choose j ≤ N.choose s*(s.choose j:ℝ) := by
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.choose_mono _ (Nat.sub_le_sub_left hj N))) (by positivity)
  have hv : 0 ≤ premium n b a (s-j) := le_min zero_le_one (by unfold price; positivity)
  unfold contribution charge mass
  field_simp
  convert mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (s.choose j)) hv) using 1 <;> ring

theorem piece_small {a : ℕ} (hj : j ≤ s) (hs : s ≤ p)
    (hu : (j:ℝ) ≤ block L R g 10) :
    contribution N n b a s j ≤ N.choose s * exp (grain L R g 25) := by
  have ha : s.choose j * ((N-s).choose (s-j):ℝ) ≤ N.choose s := by
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    have he := Nat.add_choose_eq s (N-s) s
    rw [Nat.add_sub_of_le (hs.trans (P.zone.trans P.many))] at he
    rw [he]
    exact single_le_sum (f := fun z : ℕ × ℕ => s.choose z.1 * (N-s).choose z.2)
      (fun _ _ => Nat.zero_le _) (show (j,s-j) ∈ antidiagonal s from
        mem_antidiagonal.mpr (Nat.add_sub_of_le hj))
  have hb : Rate (premium n b a (s-j)) 0 :=
    ⟨le_min zero_le_one (by unfold price;positivity),by rw [exp_zero];exact min_le_left _ _⟩
  have hh := hb.div (P.early_price (hj.trans hs) hu)
  exact mul_le_mul ha (hh.cap.trans_eq (by simp)) hh.nn (by positivity)

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem row_upper {a : ℕ} (hs : s ≤ p)
    (hu : block L R g 80 ≤ (p:ℝ)-s)
    (ha : share n b s ≤ exp (40*g-2*R) → a*L ≤ block L R g 80) :
    row n b N a s ≤ N.choose s * ((s+1:ℝ) * exp (grain L R g 25)) := by
  have hh (j : ℕ) (hj : j ∈ range (s+1)) :
      contribution N n b a s j ≤ N.choose s * exp (grain L R g 25) := by
    have hk := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases le_total (j:ℝ) (block L R g 10) with hl|hl
    · exact P.piece_small hk hs hl
    apply (P.piece_upper hk hs).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans _ (one_le_exp_iff.mpr (show 0 ≤ grain L R g 25 from (exp_pos _).le))
    rcases le_total (share n b j) (exp (40*g-2*R)) with hz|hz
    · exact P.late_price hk hs hu (ha ((decreasing b n hk).trans hz)) hz
    have hc := P.coarse (hk.trans hs) hs hs hl hz
    apply le_trans (mul_le_of_le_one_right hc.nn (min_le_left _ _))
    exact hc.cap.trans (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [P.high]) (by positivity)))
  have he := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_left_comm] at he
  exact he

end Params
end Indexed

end Response.Zigzag.Replica
end
