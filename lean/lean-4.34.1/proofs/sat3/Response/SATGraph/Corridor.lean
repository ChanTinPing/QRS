module

public import Response.SATGraph.Runway
@[expose] public section

/-!
# A single error allowance for every observed volume and test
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


def reserve (A : Type) [Fintype A] (z N b h : ℕ) (d q η δ : ℝ) :=
  let k := (↑(b+b-1:ℕ) : ℝ)
  (η + 2*(k*δ)) + (2*shortage A N b d +
    k*(1/Real.sqrt ((↑(z*b-(h+b):ℕ)+1:ℝ)*q)) + 2*shortage A N b d)

def ceiling (A : Type) [Fintype A] (z N b h T : ℕ) (d q η δ ε C ρ θ : ℝ) :=
  errorPrice A b T ε θ C (5*(4*ε^3)*T *
    (T*(2/(Fintype.card (Fin N):ℝ)) + reserve A z N b h d q η δ) +
    (4*ε^3*T*(6*b/(↑(h+b:ℕ):ℝ)) + quoteFee A (Fin N) (h+b) b T ε C ρ))

variable (R : M.Runway z N h d q η δ)
    (hn : z ≤ n) (hu : n < N) (s : M.Safe n (n*b-(h+b)) (h+b) d)

omit [Fintype D] in
theorem stipend_le :
    (stage s).stipend (stage (R.raised hn hu)) (b+b-1) q η δ ≤
      reserve A z N b h d q η δ := by
  have hm := R.wm
  have hl := Nat.mul_le_mul_right b hn
  have h₁ : (stage s).missing ≤ shortage A N b d :=
    M.mass_bad (n:=n) (m:=n*b-(h+b)) (R.wz.trans_le hn) hu.le
      (by omega) (Nat.sub_le ..) R.hd
  have h₂ : (stage (R.raised hn hu)).missing ≤ shortage A N b d :=
    M.mass_bad (n:=n+1) (m:=n*b-(h+b)+(b+b-1)) (Nat.succ_pos _) hu
      (by omega) (by rw [R.count hn]; exact Nat.le_add_right _ _) R.hd
  have hs : 1 / Real.sqrt ((↑(n*b-(h+b):ℕ)+1:ℝ)*q) ≤
      1 / Real.sqrt ((↑(z*b-(h+b):ℕ)+1:ℝ)*q) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos (by positivity) R.hq))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (add_le_add
        (Nat.cast_le.mpr (Nat.sub_le_sub_right hl _)) le_rfl) R.hq.le))
  unfold Stage.stipend reserve
  dsimp only
  gcongr

omit [Fintype D] in
theorem cost_le {ε C ρ θ : ℝ} (T : ℕ) (he : 0 ≤ ε) (hC : 0 ≤ C) :
    errorPrice A b T ε θ C (tax s (R.raised hn hu) (Fin N) T q η δ ε C ρ) ≤
      ceiling A z N b h T d q η δ ε C ρ θ := by
  have hR : 0 ≤ 1 + Packet.predictCap (b+b-1) C := by
    unfold Packet.predictCap
    positivity
  have hs := stipend_le R hn hu s
  unfold ceiling errorPrice tax
  dsimp only
  gcongr


end Slate.Garden
end Response.SATGraph
