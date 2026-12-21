module

public import Response.Zigzag.Below
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Tilt
variable {b : ℕ} {y : ℝ}

theorem downward (hb : 2 ≤ b) (hy : (b:ℝ)*2^b ≤ 8*exp y)
    (i j : ℕ) (hi : i+j < b) :
    2^j * p b y i ≤ 4 * p b y (i+1) := by
  have he := Tilt.ratio b i y
  have ht := mul_le_mul (show (i+1:ℝ) ≤ b by exact_mod_cast (show i+1 ≤ b by omega))
    (show (2:ℝ)^(i+j+1) ≤ 2^b from pow_le_pow_right₀ (by norm_num) hi)
    (by positivity) (by positivity)
  rw [pow_succ,pow_add] at ht
  have hh := mul_le_mul_of_nonneg_left (ht.trans hy) (p_pos hb y (i+1)).le
  apply le_of_mul_le_mul_right _ (exp_pos y)
  linarith [congrArg (fun z => z*(2:ℝ)^j) he]

theorem tail (hb : 6 ≤ b) (hy : (b:ℝ)*2^b ≤ 8*exp y) {k : ℕ}
    (hk : k+5 ≤ b) :
    ∑ i ∈ Ico 1 k, ((b:ℝ)-i-2.64)*p b y i ≤ 0.2*(b-k-2:ℝ)*p b y k := by
  have h2 : 2 ≤ b := by omega
  by_cases hz : k = 0
  · subst k
    have : (6:ℝ) ≤ b := by exact_mod_cast hb
    simp only [Ico_eq_empty_of_le (by decide : 0 ≤ 1),sum_empty,Nat.cast_zero]
    exact mul_nonneg (by linarith) (p_pos h2 y _).le
  have h1 : 1 ≤ k := by omega
  clear hz
  induction k, h1 using Nat.le_induction with
  | base =>
    have : (6:ℝ) ≤ b := by exact_mod_cast hb
    simp only [Ico_self,sum_empty,Nat.cast_one]
    exact mul_nonneg (by linarith) (p_pos h2 y _).le
  | succ k h1 ih =>
    have hd := downward h2 hy k 5 (by omega)
    have ht : (6:ℝ) ≤ b-(k:ℝ) := by
      have hh : (6:ℝ)+k ≤ b := by exact_mod_cast (show 6+k ≤ b by omega)
      linarith
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ (b:ℝ)-k-3 by linarith)
    have hm := mul_le_mul_of_nonneg_right ht (p_pos h2 y k).le
    rw [sum_Ico_succ_top (show 1 ≤ k by omega)]
    push_cast
    linarith [ih (by omega),p_pos h2 y k]
end Cutoff
namespace Cutoff
open Tilt
variable {b : ℕ} {y : ℝ}

theorem small_tilt (hb : 6 ≤ b) (hg : 2.64 ≤ gap b y) :
    8*exp y ≤ (b:ℝ)*2^b := by
  by_contra! h
  obtain ⟨k,rfl⟩ : ∃ k, b = k+6 := ⟨b-6,by omega⟩
  have h2 : 2 ≤ k+6 := by omega
  have hh : 0 ≤ ∑ i ∈ Ico 1 (k+6), ((k+6:ℕ)-(i:ℝ)-2.64)*p (k+6) y i := by
    simp only [show ∀ x z : ℝ, (x-2.64)*z=x*z-2.64*z by intros;ring,sum_sub_distrib,← mul_sum,Tilt.total h2]
    unfold gap at hg
    linarith
  have ht := tail hb h.le (k := k+1) (by omega)
  have he := downward h2 h.le (k+1) 4 (by omega)
  have hf := downward h2 h.le (k+2) 3 (by omega)
  have hi := downward h2 h.le (k+3) 2 (by omega)
  have hj := downward h2 h.le (k+4) 1 (by omega)
  rw [sum_Ico_succ_top (show 1 ≤ k+5 by omega),
    sum_Ico_succ_top (show 1 ≤ k+4 by omega),
    sum_Ico_succ_top (show 1 ≤ k+3 by omega),
    sum_Ico_succ_top (show 1 ≤ k+2 by omega),
    sum_Ico_succ_top (show 1 ≤ k+1 by omega)] at hh
  push_cast at hh ht
  linarith only [hh,ht,he,hf,hi,hj,p_pos h2 y (k+4)]

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Tilt
variable {b : ℕ} {y : ℝ}

theorem steps (hb : 1000 ≤ b) (hy : 8*exp y ≤ (b:ℝ)*2^b)
    (i j : ℕ) (hi : i+j+1 = b) (hj : j ≤ 4) :
    3.98 * p b y (i+1) ≤ 2^j * p b y i := by
  have he := Tilt.ratio b i y
  have ht : 3.98*(b:ℝ) ≤ 4*(i+1:ℝ) := by
    have hh : (b:ℝ) ≤ i+5 := by exact_mod_cast (show b ≤ i+5 by omega)
    linarith [show (1000:ℝ) ≤ b by exact_mod_cast hb]
  have hx : 3.98 * exp y ≤ (i+1:ℝ)*2^i*2^j := by
    rw [← hi,pow_succ,pow_add] at hy
    rw [← hi] at ht
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)^i*2^j)]
  apply le_of_mul_le_mul_right _ (exp_pos y)
  linarith [mul_le_mul_of_nonneg_left hx (p_pos (by omega : 2 ≤ b) y (i+1)).le,
    congrArg (fun z => z*(2:ℝ)^j) he]

theorem top (hb : 1000 ≤ b) (hg : 2.64 ≤ gap b y) : p b y b ≤ 1/24 := by
  have hy := small_tilt (by omega : 6 ≤ b) hg
  obtain ⟨k,rfl⟩ : ∃ k, b = k+6 := ⟨b-6,by omega⟩
  have h2 : 2 ≤ k+6 := by omega
  have hh : ∑ i ∈ Ico 1 (k+6), p (k+6) y i = 1 := Tilt.total h2 y
  have ha := steps hb hy (k+5) 0 (by omega) (by omega)
  have he := steps hb hy (k+4) 1 (by omega) (by omega)
  have hf := steps hb hy (k+3) 2 (by omega) (by omega)
  have hi := steps hb hy (k+2) 3 (by omega) (by omega)
  have hj := steps hb hy (k+1) 4 (by omega) (by omega)
  rw [sum_Ico_succ_top (show 1 ≤ k+5 by omega),
    sum_Ico_succ_top (show 1 ≤ k+4 by omega),
    sum_Ico_succ_top (show 1 ≤ k+3 by omega),
    sum_Ico_succ_top (show 1 ≤ k+2 by omega),
    sum_Ico_succ_top (show 1 ≤ k+1 by omega)] at hh
  have ht : 0 ≤ ∑ i ∈ Ico 1 (k+1), p (k+6) y i :=
    sum_nonneg fun _ _ => (p_pos h2 y _).le
  linarith only [hh,ht,ha,he,hf,hi,hj]

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Tilt Residue
variable {n b k s : ℕ} {y : ℝ}

def cost (n b k : ℕ) (y : ℝ) (s : ℕ) :=
  annealed n b s * majorant (n-s*b) b (k-s) y

theorem peel {x j : ℕ} (hb : 2 ≤ b) (hx : b ≤ x) (hj : 0 < j) (y : ℝ) :
    (x.choose b:ℝ) * (((2:ℝ)^(b.choose 2))⁻¹ * majorant (x-b) b (j-1) y) =
      majorant x b j y * ((j:ℝ) * p b y b) := by
  rw [Residue.ratio hx]
  cases j with
  | zero => omega
  | succ j =>
    have hz := z_pos hb y
    have := Nat.factorial_pos j
    rw [Nat.succ_sub_one,majorant,majorant,Tilt.p,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp

theorem reduce (hb : 2 ≤ b) (hs : (s+1)*b ≤ n) (hk : s < k) (y : ℝ) :
    (s+1:ℝ) * cost n b k y (s+1) ≤ cost n b k y s * (((k-s:ℕ):ℝ)*p b y b) := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (mats_step n b s)
  push_cast at he
  have hn : b ≤ n-s*b := by rw [Nat.add_mul,one_mul] at hs;omega
  have hp := peel hb hn (Nat.sub_pos_of_lt hk) y
  rw [cost,cost,mul_assoc (annealed n b s),← hp,Nat.add_mul,one_mul,← Nat.sub_sub,
    ← Nat.sub_sub]
  have hz := z_pos hb y
  have hm : 0 ≤ majorant (n-s*b-b) b (k-s-1) y := by unfold majorant; positivity
  rw [annealed,annealed,pow_succ]
  field_simp
  linarith [mul_le_mul_of_nonneg_right he hm]

theorem decline (hb : 2 ≤ b) (hs : (s+1)*b ≤ n) (hk : s < k)
    (hy : p b y b ≤ 1/24) (hr : k ≤ 24*s) :
    cost n b k y (s+1) ≤ (23/24) * cost n b k y s := by
  have hz := z_pos hb y
  have hn : 0 ≤ cost n b k y s := by unfold cost annealed majorant;positivity
  have he : ((k-s:ℕ):ℝ)*p b y b ≤ (s+1:ℝ)*(23/24) := by
    refine le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) ?_
    have : ((k-s:ℕ):ℝ) ≤ 23*s := by exact_mod_cast (show k-s ≤ 23*s by omega)
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<s+1 by positivity)
  exact (reduce hb hs hk y).trans ((mul_le_mul_of_nonneg_left he hn).trans_eq (by ring))

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Tilt Residue
variable {n b k s : ℕ} {y : ℝ}

def start (n b : ℕ) := ⌊(0.043:ℝ)*n/b⌋₊

theorem small (hb : 0 < b) : 1000*(start n b*b) ≤ 43*n := by
  have he := (le_div_iff₀ (show (0:ℝ)<b by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ (0.043:ℝ)*n/b))
  unfold start
  exact_mod_cast (show (1000:ℝ)*(⌊(0.043:ℝ)*n/b⌋₊*b) ≤ 43*n by linarith)

theorem legal (hb : 0 < b) : fits n b (start n b) := by
  have := small (n := n) hb
  rw [fits,mul_assoc]
  omega

theorem reach (h : Tilt.narrow n b k) (hb : 1000 ≤ b) (hn : 1000*b ≤ n) :
    k ≤ 24*start n b := by
  have ht := (div_lt_iff₀ (show (0:ℝ)<b by positivity)).mp
    (Nat.lt_floor_add_one ((0.043:ℝ)*n/b))
  have hb' : (1000:ℝ) ≤ b := by exact_mod_cast hb
  have hn' : 1000*(b:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1000*((start n b:ℝ)*b) ≥ 42*n := by unfold start;linarith
  exact_mod_cast (show (k:ℝ) ≤ 24*start n b by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<b by positivity)
    linarith [h.2,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) k)])

def angle (n b k : ℕ) :=
  yStar b (X n b (start n b)) (J k (start n b))

theorem angle_ok (h : Tilt.narrow n b k) (hb : 1000 ≤ b) (hn : 1000*b ≤ n)
    (hg : 2.54 ≤ (b:ℝ)-n/k) : p b (angle n b k) b ≤ 1/24 := by
  have hf := budget (legal (n := n) (by omega : 0 < b))
  have hj := (h.1.room hf).1
  have hr : (k:ℝ) ≤ 24*start n b := by exact_mod_cast reach h hb hn
  apply top hb
  rw [angle,gap_eq (by omega : 2 ≤ b) (stationary h.1 hf),le_sub_comm,div_le_iff₀ hj]
  rw [le_sub_comm,div_le_iff₀ h.1.pos] at hg
  unfold X J
  linarith

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Tilt Residue
variable {n b k s : ℕ}

theorem majorant_le (hb : 2 ≤ b) (hx : 1 ≤ n) (hk : 1 ≤ k) (y : ℝ) :
    majorant n b k y ≤ n * exp (logWeight b n k y) := by
  have hz := z_pos hb y
  have hp := Nat.factorial_pos n
  have hq := Nat.factorial_pos k
  unfold majorant
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_exp,log_mul (by positivity) (by positivity),log_exp]
  unfold Tilt.logWeight Tilt.g Tilt.free
  linarith [(factorial_error hk).1,(factorial_error hx).2]

theorem origin (h : Tilt.narrow n b k) (hb : 1000 ≤ b) (hn : 1000*b ≤ n) :
    cost n b k (angle n b k) (start n b) ≤
      n * (annealed n b (start n b) * termWeight n b k (start n b)) := by
  have hf := legal (n := n) (by omega : 0 < b)
  have he := (h.1.room (budget hf)).1
  unfold J at he
  have hk : start n b < k := by exact_mod_cast sub_pos.mp he
  have hu : start n b*b < n := by unfold fits at hf; rw [mul_assoc] at hf;omega
  have hx : ((n-start n b*b:ℕ):ℝ) = X n b (start n b) := by
    rw [Nat.cast_sub hu.le,Nat.cast_mul];rfl
  have hj : ((k-start n b:ℕ):ℝ) = J k (start n b) := by rw [Nat.cast_sub hk.le];rfl
  have hh := majorant_le (by omega : 2 ≤ b)
    (Nat.sub_pos_of_lt hu) (Nat.sub_pos_of_lt hk) (angle n b k)
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n (start n b*b))) (exp_pos _).le)
  rw [hx,hj] at hh'
  rw [cost,mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left hh' (by unfold annealed;positivity)

theorem compare (h : Tilt.narrow n b k) (hb : 1000 ≤ b) (hn : 1000*b ≤ n)
    (hg : 2.54 ≤ (b:ℝ)-n/k) (hs : start n b ≤ s) (hk : s ≤ k) (hx : s*b ≤ n) :
    cost n b k (angle n b k) s ≤ exp (-((s-start n b:ℕ):ℝ)/24) *
      (n * (annealed n b (start n b) * termWeight n b k (start n b))) := by
  induction s, hs using Nat.le_induction with
  | base => simpa using origin h hb hn
  | succ s hs ih =>
    have hh := decline (by omega : 2 ≤ b) hx hk (angle_ok h hb hn hg)
      (by have := reach h hb hn; omega)
    have hz := z_pos (by omega : 2 ≤ b) (angle n b k)
    have he : 0 ≤ cost n b k (angle n b k) s := by unfold cost annealed majorant; positivity
    have hu : 23/24 ≤ exp (-1/24) := by linarith [add_one_le_exp (-1/24)]
    refine hh.trans ((mul_le_mul hu (ih (by omega) ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hx))
      he (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← exp_add,Nat.succ_sub hs,Nat.cast_succ]
    ring_nf

theorem heavy_bound (h : Tilt.narrow n b k) (hb : 1000 ≤ b) (hn : 1000*b ≤ n)
    (hg : 2.54 ≤ (b:ℝ)-n/k) (hs : ¬fits n b s) (hk : s ≤ k) (hx : s*b ≤ n) :
    cost n b k (angle n b k) s ≤ exp (-(n:ℝ)/(4000*b)) *
      (n * (annealed n b (start n b) * termWeight n b k (start n b))) := by
  have ha := small (n := n) (by omega : 0 < b)
  rw [fits,mul_assoc] at hs
  have ht : start n b ≤ s := by
    by_contra! h'
    have := Nat.mul_le_mul_right b h'.le
    omega
  refine (compare h hb hn hg ht hk hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold annealed termWeight;positivity)
  have he : 7*n ≤ 1000*((s-start n b)*b) := by rw [Nat.sub_mul];omega
  have he' : 7*(n:ℝ) ≤ 1000*(((s-start n b:ℕ):ℝ)*b) := by exact_mod_cast he
  rw [exp_le_exp,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Cutoff
#print axioms Cutoff.heavy_bound

end Response.Zigzag.Replica
end
