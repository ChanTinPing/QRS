module

public import Response.SATGraph.CalibratedResidual
public import Response.SATGraph.Billing
@[expose] public section

/-!
# A finite window verified at the two endpoint sizes

The constants are deliberately uniform over the observation window.
Only deterministic histogram bounds and the iid deviation estimate
are needed; there is no hypothesis concerning a posterior limit.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
open Real
namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h n b m : ℕ} [NeZero b] {d q η δ : ℝ}
    {M : Garden A X D b}

def shortage (A : Type) [Fintype A] (N b : ℕ) (d : ℝ) :=
  tripleRisk (Fintype.card A) N b (N*b) d

theorem risk_le (hm : 0 < m) (hle : m ≤ n) (D : ℝ) (hD : 0 < D) :
    risk m D d ≤ risk n D d := by
  rw [risk,risk,Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))

omit [Fintype D] in
theorem mass_bad (M : Garden A X D b)
    (hn : 0 < n) (hu : n ≤ N) (hm : 0 < m) (hv : m ≤ n*b) (hd : 0 ≤ d) :
    bad (sample (iid M.q (Fin n)) M.p (Fin m)) (M.good n m d) ≤ shortage A N b d := by
  refine (M.bulk hn hm hd).trans ?_
  let hh := risk_le (d:=d) hn hu b (Nat.cast_pos.mpr (NeZero.pos b))
  let ht := risk_le (d:=d) hm (hv.trans (Nat.mul_le_mul_right _ hu)) 1 zero_lt_one
  unfold shortage tripleRisk
  gcongr

structure Runway (M : Garden A X D b) (z N h : ℕ) (d q η δ : ℝ) : Prop where
  wz : 0 < z
  wm : 0 < z*b-(h+b)
  hd : 0 ≤ d
  hq : 0 < q
  lo : ∀ a, q ≤ M.p.w a
  rare : shortage A N b d < 1
  eta : 0 ≤ η
  delta : 0 ≤ δ
  capacity : 2*d+(2*(b+b-1)+1:ℕ) ≤ (h+1:ℕ)*q
  remove : d+↑(b+b-1:ℕ) ≤ (↑(z*b-(h+b):ℕ):ℝ)*q
  support : d < (↑(z*b:ℕ):ℝ)*q
  outside : (↑(h+1:ℕ):ℝ)+2*d+↑(b+b-1:ℕ) ≤ ((↑(z*b:ℕ):ℝ)*q-d-1)*δ
  ratio : (2*↑(N*b:ℕ)+↑(h+1:ℕ))*d ≤ η*(↑(h+1:ℕ)*((↑(z*b:ℕ):ℝ)*q-d))

namespace Runway
variable (R : M.Runway z N h d q η δ) (hn : z ≤ n) (hu : n < N)

include R hn in
omit [Fintype D] in
theorem count : (n+1)*b = (n*b-(h+b)+(b+b-1))+(h+1) := by
  have hb := NeZero.pos b
  have hm := R.wm
  have hl := Nat.mul_le_mul_right b hn
  rw [Nat.succ_mul]
  omega

include R hn hu in
omit [Fintype D] in
theorem side_ticket :
    HoleTariff M.p ((n+1)*b) (n*b-(h+b)+(b+b-1)) (h+1) (b+b-1) d η δ := by
  have lo (a : A) : (↑(z*b:ℕ):ℝ)*q ≤ ↑((n+1)*b:ℕ)*M.p.w a :=
    mul_le_mul (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _))))
      (R.lo a) R.hq.le (by positivity)
  refine ⟨R.count hn, Nat.succ_pos _, R.delta, R.eta, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a => R.capacity.trans (mul_le_mul_of_nonneg_left (R.lo a) (by positivity))
  · intro a
    refine R.remove.trans (mul_le_mul (Nat.cast_le.mpr ?_) (R.lo a) R.hq.le (by positivity))
    exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right b hn) _).trans (Nat.le_add_right _ _)
  · exact fun a => R.support.trans_le (lo a)
  · intro a
    refine le_trans ?_ (R.outside.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub (sub_le_sub (lo a) le_rfl) le_rfl) R.delta))
    exact add_le_add (add_le_add (mul_le_of_le_one_right (by positivity) (max_one M.p a))
      le_rfl) le_rfl
  · intro a
    refine le_trans ?_ (R.ratio.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub (lo a) le_rfl) (by positivity)) R.eta))
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right b hu)) (by positivity))
      le_rfl) R.hd

include R hn hu in
omit [Fintype D] in
theorem raised :
    M.Safe (n+1) (n*b-(h+b)+(b+b-1)) (h+1) d := by
  have hm := R.wm
  have hs := Nat.mul_le_mul_right b hn
  have ht := R.count hn
  refine ⟨ht,(M.mass_bad (Nat.succ_pos n) hu (by omega) (by rw [ht]; exact Nat.le_add_right _ _) R.hd).trans_lt R.rare,?_⟩
  intro a
  have hgap := (R.side_ticket hn hu).capacity a
  have hb := NeZero.pos b
  rw [ht,Nat.cast_add _ (h+1),add_sub_cancel_left]
  exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega))) hgap

end Runway

end Slate.Garden
end Response.SATGraph
