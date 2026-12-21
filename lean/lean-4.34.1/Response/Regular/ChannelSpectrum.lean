module

public import Response.Regular.ChannelBounds
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read Response.Regular.Slot Response.Regular.Pivot
open Real
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [LinearOrder C] {n : ℕ} {p : ℝ} (o : C)

def spectrum (p : ℝ) (n : ℕ) :=
  eigen o (rare p (Fintype.card C) n)
    (beta p (Fintype.card C) n) (beta p (Fintype.card C) n - gamma p (Fintype.card C) n)

theorem traces (g : FixedInput C (n+1) p) (j : ℕ) :
    Matrix.trace ((Slot.step C (n+1) p)^(j+1)) = 1 + traceExcess (spectrum o p n) j :=
  trace_step g (by omega) (flag o (laws g)) j

variable (g : FixedInput C (n+1) p) (h : 20 ≤ Fintype.card C)
    (s : 20*(n+1) < (Fintype.card C)^2)
    (a : (Fintype.card C:ℝ)*(1-(Fintype.card C:ℝ)*p) ≤ 1)

include g h s a

theorem stability : safe C (n+1) p := by
  obtain ⟨i⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨lin,sq⟩ := conditions i (bounds g h s a)
  exact safe_of_flag (flag i (laws g)) lin sq

set_option maxHeartbeats 300000 in
theorem ratio :
    let T := wordPorts (d:=n+1) (C:=C)
    let P := singlePort (n:=n+1) (C:=C)
    constant T (pairedLaw p) (Low.reference p) /
      (constant P (fun y => starLaw p y.val) (headTable p (n+1)))^2 =
        exp (-Real.log (pairDet ((n+1:ℕ):ℝ) (spectrum o p n))/2) := by
  obtain ⟨lin,sq⟩ := conditions o (bounds g h s a)
  exact matched g (by omega) (flag o (laws g)) lin sq

end Response.Regular.Channel
