module

public import SATDotRayArms
public import SATDotRayRead
@[expose] public section

/-! Signed moment error transport.  The amplified initial error is paid
*before* rounding each combined digit; the two signs share a base. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Atom Arms Finset
set_option exponentiation.threshold 2000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def scale832 : ℕ := 2^832

def Near (x y e : ℝ) : Prop := y - e ≤ x ∧ x ≤ y + e

theorem Near.widen {x y e d : ℝ} (h : Near x y e) (he : e ≤ d) : Near x y d :=
  ⟨le_trans (sub_le_sub_left he _) h.1, h.2.trans (add_le_add_right he _)⟩

theorem Near.diff {x y z t e : ℝ} (h : Near x y e) (g : Near z t e) :
    Near (x-z) (y-t) (e*2) := by
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

def trueP := moment w u v (fun a => (1-u a)*(1-v a))
def trueN := minus w v

structure Enclosure (P : ℕ → ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℤ) : Prop where
  initP : ∀ i j, i ≤ 124 → j ≤ 124 →
    Near (trueP i j 0*scale832) (P i j 0) (2^152)
  initN : ∀ n, n ≤ 248 → Near (trueN n 0*scale832) (N n 0) (2^152)
  stepP : ∀ i j k, i+k+1 ≤ 124 → j+k+1 ≤ 124 →
    P i j (k+1) + P i (j+1) k + P (i+1) j k = P i j k + P (i+1) (j+1) k
  stepN : ∀ n k, n+k+1 ≤ 248 → N n (k+1) = N (n+1) k - N n k

variable {P : ℕ → ℕ → ℕ → ℕ} {N : ℕ → ℕ → ℤ}

theorem Enclosure.positive (h : Enclosure P N) (i j k : ℕ)
    (hi : i+k ≤ 124) (hj : j+k ≤ 124) :
    Near (trueP i j k*scale832) (P i j k) (2^152*4^k) := by
  induction k generalizing i j with
  | zero => simpa using h.initP i j hi hj
  | succ k ih =>
    have hx := (ih i j (by omega) (by omega)).diff (ih i (j+1) (by omega) (by omega))
    have hy := (ih (i+1) j (by omega) (by omega)).diff
      (ih (i+1) (j+1) (by omega) (by omega))
    have hz := hx.diff hy
    have hr : (P i j (k+1):ℝ) + P i (j+1) k + P (i+1) j k =
        (P i j k:ℝ) + P (i+1) (j+1) k := by exact_mod_cast h.stepP i j k hi hj
    have he : trueP i j (k+1) =
        trueP i j k - trueP i (j+1) k - trueP (i+1) j k + trueP (i+1) (j+1) k :=
      positive_step w u v i j k
    rw [he,pow_succ (4:ℝ) k]
    constructor <;> linarith only [hz.1,hz.2,hr]

theorem Enclosure.negative (h : Enclosure P N) (n k : ℕ)
    (hn : n+k ≤ 248) : Near (trueN n k*scale832) (N n k) (2^152*2^k) := by
  induction k generalizing n with
  | zero => simpa using h.initN n hn
  | succ k ih =>
    have hz := (ih (n+1) (by omega)).diff (ih n (by omega))
    have he : trueN n (k+1) = trueN (n+1) k - trueN n k := negative_step w v n k
    rw [he,pow_succ (2:ℝ) k,h.stepN n k hn,Int.cast_sub]
    constructor <;> linarith only [hz.1,hz.2]

theorem Enclosure.combined (h : Enclosure P N) (i j k : ℕ)
    (hi : i+k ≤ 124) (hj : j+k ≤ 124) :
    Near (moments w u v i j k*scale832) ((P i j k:ℝ) + N (i+j+k) k) (2^401) := by
  have hk : k ≤ 124 := by omega
  have hp := (h.positive i j k hi hj).widen
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
      (by positivity : (0:ℝ) ≤ 2^152))
  have hn := (h.negative (i+j+k) k (by omega)).widen
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      (by positivity : (0:ℝ) ≤ 2^152))
  change Near ((trueP i j k + trueN (i+j+k) k)*scale832) _ _
  constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2]

def DigitTest (x : ℕ) (y : ℤ) (z : ℕ) : Bool :=
  decide ((x:ℤ)+y+((2^401:ℕ):ℤ)+((bias * 2^464:ℕ):ℤ) ≤ ((z * 2^464:ℕ):ℤ))

theorem Enclosure.upper (h : Enclosure P N) (i j k z : ℕ)
    (hi : i+k ≤ 124) (hj : j+k ≤ 124)
    (ht : DigitTest (P i j k) (N (i+j+k) k) z) :
    moments w u v i j k * (grid:ℝ) + bias ≤ (z:ℝ) := by
  have hp := (h.combined i j k hi hj).2
  have he : (P i j k:ℝ) + (N (i+j+k) k:ℝ) + 2^401 + (bias:ℝ) * 2^464 ≤ (z:ℝ) * 2^464 := by
    exact_mod_cast of_decide_eq_true ht
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^464)
  rw [show (scale832:ℝ) = (grid:ℝ)*2^464 by norm_num [scale832,grid]] at hp
  linarith only [hp,he]

#print axioms Enclosure.upper
def term (x : Fin 62) (a b : ℕ) : ℕ :=
  (a-b)*(scale-(raw x).1)/scale

def Trajectory (Q : Fin 62 → ℕ → ℕ → ℕ) : Prop :=
  ∀ x i j, i+1 ≤ 124 → i+1+j ≤ 248 → Q x (i+1) j = term x (Q x i j) (Q x i (j+1))

def Start (Q : Fin 62 → ℕ → ℕ → ℕ) : Prop :=
  ∀ x j, j ≤ 248 → Near (row x 0 j * scale832) (Q x 0 j) 32767

theorem row_nonneg (x : Fin 62) (i j : ℕ) : 0 ≤ row x i j := by
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (w_nonneg _) (pow_nonneg (u_mem _).1 _))
    (pow_nonneg (v_mem _).1 _)

theorem term_approx (x : Fin 62) (a b : ℕ) :
    (term x a b:ℝ) ≤ ((a-b:ℕ):ℝ)*left x ∧ ((a-b:ℕ):ℝ)*left x ≤ (term x a b:ℝ)+1 := by
  have h : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  unfold left term
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ h).mpr
    exact_mod_cast Nat.div_mul_le_self ((a-b)*(scale-(raw x).1)) scale
  · apply (div_le_iff₀ h).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul scale_pos).mp
      (Nat.lt_succ_self ((a-b)*(scale-(raw x).1)/scale))).le

theorem term_near {a b : ℕ} {s t e : ℝ} (x : Fin 62) (hn : 0 ≤ left x*(s-t))
    (hs : Near s a e) (ht : Near t b e) : Near (left x*(s-t)) (term x a b) (e*2+1) := by
  obtain ⟨hp,hu⟩ := left_unit x
  have he : 0 ≤ e := by linarith only [hs.1,hs.2]
  have hz := mul_le_mul_of_nonneg_right hu he
  have h := hs.diff ht
  have h₁ := mul_le_mul_of_nonneg_left h.1 hp
  have h₂ := mul_le_mul_of_nonneg_left h.2 hp
  obtain ⟨ha,hb⟩ := term_approx x a b
  by_cases hc : b ≤ a
  · rw [Nat.cast_sub hc] at ha hb
    constructor <;> linarith only [ha,hb,h₁,h₂,hz]
  · have heq : term x a b = 0 := by simp [term,Nat.sub_eq_zero_of_le (not_le.mp hc).le]
    rw [heq,Nat.cast_zero]
    have he' : (a:ℝ) < (b:ℝ) := by exact_mod_cast not_le.mp hc
    have hp' := mul_le_mul_of_nonneg_left he'.le hp
    constructor <;> linarith only [hn,he,h₂,hz,hp']

theorem row_near {Q : Fin 62 → ℕ → ℕ → ℕ} (hq : Start Q) (ht : Trajectory Q)
    (x : Fin 62) (i j : ℕ) (hi : i ≤ 124) (hj : i+j ≤ 248) :
    Near (row x i j * scale832) (Q x i j) (32768*2^i-1) := by
  induction i generalizing j with
  | zero =>
    rw [pow_zero,mul_one,show (32768:ℝ)-1=32767 by norm_num]
    exact hq x j (by omega)
  | succ i ih =>
    have eq : row x (i+1) j * scale832 =
        left x * (row x i j * scale832 - row x i (j+1) * scale832) := by
      rw [row_step]; ring
    have hn : 0 ≤ row x (i+1) j * scale832 :=
      mul_nonneg (row_nonneg x _ _) (by positivity)
    rw [eq] at hn
    rw [eq,ht x i j hi hj,show (32768:ℝ)*2^(i+1)-1=(32768*2^i-1)*2+1 by ring]
    exact term_near x hn (ih j (by omega) (by omega)) (ih (j+1) (by omega) (by omega))

theorem row_sum_near {Q : Fin 62 → ℕ → ℕ → ℕ} (hq : Start Q) (ht : Trajectory Q)
    (i j : ℕ) (hi : i ≤ 124) (hj : i+j ≤ 248) :
    Near ((∑ x,row x i j) * scale832) ((∑ x,Q x i j:ℕ):ℝ) (2^152) := by
  have h : (32768:ℝ)*2^i-1 ≤ 2^139 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    linarith only [hp]
  have h₀ := sum_le_sum (s:=univ) fun x _ => ((row_near hq ht x i j hi hj).widen h).1
  have h₁ := sum_le_sum (s:=univ) fun x _ => ((row_near hq ht x i j hi hj).widen h).2
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ←sum_mul,←Nat.cast_sum,Nat.cast_ofNat] at h₀ h₁
  constructor <;> linarith only [h₀,h₁]

theorem build_enclosure (Q : Fin 62 → ℕ → ℕ → ℕ) (hq : Start Q) (ht : Trajectory Q)
    (P : ℕ → ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℤ)
    (hP : ∀ i j, i ≤ 124 → j ≤ 124 → P i j 0 = ∑ x,Q x i j)
    (hN : ∀ n, n ≤ 248 → N n 0 = ((∑ x,Q x 0 n:ℕ):ℤ))
    (p : ∀ i j k, i+k+1 ≤ 124 → j+k+1 ≤ 124 →
      P i j (k+1) + P i (j+1) k + P (i+1) j k = P i j k + P (i+1) (j+1) k)
    (n : ∀ i k, i+k+1 ≤ 248 → N i (k+1) = N (i+1) k - N i k) :
    Enclosure P N := by
  refine ⟨?_,?_,p,n⟩
  · intro i j hi hj
    rw [hP i j hi hj,trueP,←row_sum]
    exact row_sum_near hq ht i j hi (by omega)
  · intro i hi
    rw [hN i hi,trueN,minus_zero,Int.cast_natCast]
    exact row_sum_near hq ht 0 i (by omega) (by omega)

#print axioms build_enclosure
end Response.SATSign.Middle.NorthFinite.RayMoment
