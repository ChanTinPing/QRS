module

public import SATDotRayAtom
public import SATDotRayThin
@[expose] public section
open Finset
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SATSign.Schur (binMass binMass_nonneg binMass_succ)
set_option maxHeartbeats 3000000

def D (u v c : ℝ) := coeff (bin v) u v c
def I (u v c : ℝ) := coeff (inner v) u v c

theorem inner_reduce (v : ℝ) (r h : ℕ) :
    inner v (r+2) h =
      bin v (r+2) h - 2*v*bin v (r+1) h + v^2*bin v r h := by
  match h with
  | 0 => simp [inner,bin_zero,pow_succ];ring
  | 1 =>
    rw [inner,bin_step,bin_step,bin_zero,bin_zero,pow_succ]
    ring
  | h+2 =>
    rw [inner,bin_step v (r+1),bin_step v r (h+1),bin_step v r h]
    ring

theorem bridge (u v c : ℝ) (s r : ℕ) :
    I u v c (s+2) (r+2) = u^2 * D u v c s (r+2) +
      2*u*c * D u v c s (r+1) + c^2 * D u v c s r := by
  have he : I u v c (s+2) (r+2) =
      D u v c (s+2) (r+2) - 2*v*D u v c (s+2) (r+1) + v^2*D u v c (s+2) r := by
    simp only [I,D,coeff,expand,inner_reduce,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hx (a b : ℕ) : D u v c (a+1) (b+1) =
      u*D u v c a (b+1) + c*D u v c a b + v*D u v c (a+1) b :=
    (outer_series u v c).step _ _
  rw [he]
  linear_combination hx (s+1) (r+1) - v*hx (s+1) r + u*hx s (r+1) + c*hx s r

structure Bound (p q W u v c : ℝ) : Prop where
  hp : 0 ≤ p
  hp' : p ≤ 1
  hq : 0 ≤ q
  hq' : q ≤ 1
  hw : 0 < W
  hW : 1-W = (1-p)*(1-q)
  hu : W*u = p*(1-q)
  hv : W*v = (1-p)*q
  hc : W*c = p*q

variable {p q W u v c : ℝ}

theorem positive (h : Bound p q W u v c) (s r : ℕ) : 0 ≤ D u v c s r := by
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (by rw [h.hu]; exact mul_nonneg h.hp (sub_nonneg.mpr h.hq')) h.hw
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (by rw [h.hv];exact mul_nonneg (sub_nonneg.mpr h.hp') h.hq) h.hw
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_right (by rw [h.hc];exact mul_nonneg h.hp h.hq) h.hw
  unfold D coeff expand
  exact sum_nonneg fun _ _ => by unfold bin;positivity

def col (n : ℕ) (p q : ℝ) (s r : ℕ) :=
  ∑ i ∈ range n, binMass p i s * binMass q i r

theorem col_cap (h : Bound p q W u v c) (n s r : ℕ) :
    W * col n p q s r ≤ D u v c s r := by
  have hd : 0 ≤ 1-W := by rw [h.hW]; exact mul_nonneg (sub_nonneg.mpr h.hp') (sub_nonneg.mpr h.hq')
  have hx : 0 ≤ p*(1-q) := mul_nonneg h.hp (sub_nonneg.mpr h.hq')
  have hy : 0 ≤ (1-p)*q := mul_nonneg (sub_nonneg.mpr h.hp') h.hq
  have hz := mul_nonneg h.hp h.hq
  have H : Series (bin v) u v c (D u v c) := outer_series u v c
  induction n generalizing s r with
  | zero => simpa only [col,range_zero,sum_empty,mul_zero] using positive h s r
  | succ n ih =>
    have hh (s r : ℕ) : W * col (n+1) p q s r =
        (1-W) * (W * col n p q s r) +
        (if s = 0 then 0 else p*(1-q) * (W * col n p q (s-1) r)) +
        (if r = 0 then 0 else (1-p)*q * (W * col n p q s (r-1))) +
        (if s = 0 ∨ r = 0 then 0 else p*q * (W * col n p q (s-1) (r-1))) +
        W*(binMass p 0 s*binMass q 0 r) := by
      rw [col,sum_range_succ',mul_add]
      congr 1
      cases s <;> cases r <;>
        simp only [h.hW,col,binMass_succ,Nat.succ_ne_zero,ite_false,ite_true,
          Nat.add_sub_cancel,true_or,false_or,add_zero,mul_sum,←sum_add_distrib] <;>
        apply sum_congr rfl <;> intro i _ <;> ring
    rw [hh]
    have h0 := mul_le_mul_of_nonneg_left (ih s r) hd
    cases s <;> cases r
    · simp only [ite_true,true_or,add_zero,show binMass p 0 0 = 1 by simp [binMass],
        show binMass q 0 0 = 1 by simp [binMass],mul_one]
      rw [H.init,bin_zero,pow_zero] at h0 ⊢
      linarith only [h0]
    · rename_i r
      simp only [ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,true_or,add_zero,
        show binMass q 0 (r+1) = 0 by simp [binMass],mul_zero]
      refine (add_le_add h0 (mul_le_mul_of_nonneg_left (ih 0 r) hy)).trans ?_
      rw [←h.hv,H.init,H.init,bin_zero,bin_zero,pow_succ]
      exact le_of_eq (by ring)
    · rename_i s
      simp only [ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,or_true,add_zero,
        show binMass p 0 (s+1) = 0 by simp [binMass],zero_mul,mul_zero]
      refine (add_le_add h0 (mul_le_mul_of_nonneg_left (ih s 0) hx)).trans ?_
      rw [←h.hu,H.edge]
      exact le_of_eq (by ring)
    · rename_i s r
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,false_or,
        show binMass p 0 (s+1) = 0 by simp [binMass],zero_mul,mul_zero,add_zero]
      refine (add_le_add (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left (ih s (r+1)) hx))
        (mul_le_mul_of_nonneg_left (ih (s+1) r) hy))
        (mul_le_mul_of_nonneg_left (ih s r) hz)).trans ?_
      rw [←h.hu,←h.hv,←h.hc,H.step]
      exact le_of_eq (by ring)

#print axioms col_cap
end Response.SATSign.Middle.NorthFinite.Atom.Race
