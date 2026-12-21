module

public import SATDotRaySeed
@[expose] public section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Arms
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000

def seek (g z n : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 => roundPacket (seek g z n j * g) n

def chainA (x : Arms.Idx) :=
  seek (write (inc x) 98) (write (inner1 x) 98) 98
def chainB (x : Arms.Idx) :=
  seek (write (inc x) 26) (write (outer0 x) 26) 26

theorem close_seed (x : Arms.Idx) (j : ℕ) :
    Close (inner1 x j) (coin (Arms.left x.1) j) (j+1) := by
  match j with
  | 0 =>
    simpa [inner1,coin,Arms.left] using ratio_floor (scale-(raw x.1).1) scale_pos
  | 1 =>
    have h := ratio_floor (raw x.1).1 scale_pos
    have hp : (0:ℝ) < scale := by exact_mod_cast scale_pos
    have he : 1-Arms.left x.1 = ((raw x.1).1:ℝ)/scale := by
      rw [Arms.left,Nat.cast_sub (admissible x.1).2.1]
      field_simp
      ring
    rw [inner1,coin,he,Nat.cast_one]
    exact ⟨h.lo,h.hi.trans (div_le_div_of_nonneg_right (by norm_num) K_pos.le)⟩
  | n+2 =>
    rw [coin,inner1]
    constructor <;> simp [des]
    positivity

theorem streamA (x : Arms.Idx) (s : ℕ) :
    Under (actA x (s+1)) (dec (chainA x s)) 98 ((4851+(s:ℝ)*4949)/K58) := by
  induction s with
  | zero =>
    rw [show actA x 1 = coin (Arms.left x.1) by funext j; exact actA_init _ _]
    have h := under_geom (prob_coin (left_unit x.1)) (inner1 x) (close_seed x) 98
    rw [chainA,seek]
    convert! h using 1
    push_cast
    ring
  | succ s ih =>
    rw [show actA x (s+1+1) = conv (actA x (s+1)) (kernel (u x) (v x)) by
      funext j; exact actA_next x (s+1) j]
    have h := under_geom (prob_kernel (u_mem x) (v_mem x)) (inc x) (inc_close x) 98
    rw [chainA,seek,Nat.cast_succ]
    convert! ih.step h (by decide) using 1
    push_cast
    ring

theorem streamB (x : Arms.Idx) (t : ℕ) :
    Under (actB x t) (dec (chainB x t)) 26 ((351+(t:ℝ)*377)/K58) := by
  induction t with
  | zero =>
    rw [show actB x 0 = geom (v x) by funext j; exact actB_init _ _]
    have h := under_geom (prob_geom (v_mem x)) (outer0 x) (outer_close x) 26
    rw [chainB,seek]
    convert! h using 1
    push_cast
    ring
  | succ t ih =>
    rw [show actB x (t+1) = conv (actB x t) (kernel (u x) (v x)) by
      funext j; exact actB_next x t j]
    have h := under_geom (prob_kernel (u_mem x) (v_mem x)) (inc x) (inc_close x) 26
    rw [chainB,seek,Nat.cast_succ]
    convert! ih.step h (by decide) using 1
    push_cast
    ring

theorem leftBudget (x : Arms.Idx) {s : ℕ} (hs : s ≤ 97) :
    Under (actA x (s+1)) (dec (chainA x s)) 98 (484904/K58) := by
  have h := streamA x s
  have he : (s:ℝ) ≤ 97 := by exact_mod_cast hs
  exact {h with loss := h.loss.trans (div_le_div_of_nonneg_right (by linarith only [he]) K_pos.le)}

theorem rightBudget (x : Arms.Idx) {t : ℕ} (ht : t ≤ 26) :
    Under (actB x t) (dec (chainB x t)) 26 (10153/K58) := by
  have h := streamB x t
  have he : (t:ℝ) ≤ 26 := by exact_mod_cast ht
  exact {h with loss := h.loss.trans (div_le_div_of_nonneg_right (by linarith only [he]) K_pos.le)}
#print axioms leftBudget
#print axioms rightBudget
end Response.SATSign.Middle.NorthFinite.Atom.Markov

