module

public import Response.SATGraph.Corridor
@[expose] public section

/-!
# The same observation used for the entropy inequality is calibrated

No choice of a subsequence, a distinguished volume, or a distinguished
exposure time occurs in this estimate. The tested residual is evaluated
on exactly the corrected pair of reports in `ordinary`.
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

open Stage

def squared (M : Garden A X D b) (H : ℕ) [NeZero H] (c : Bool) (f : UnitTest A)
    (Y : Reports M.p H) : ℝ :=
  (M.residual c f (Panel.center Y))^2

variable [Nonempty A] [NeZero N] [NeZero (h+b)]
    {δ₀ η₀ c₀ ε K C r ρ θ : ℝ}
    (J : M.Road z N h d δ₀ c₀ η₀)
    (l : M.License (h+b) d ρ θ ε K C r) (T : ℕ)
    (R : M.Runway z N h d q η δ)
    (norm : ∀ w : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ C)
    (c : Bool) (f : UnitTest A)

include R norm in
theorem instrument_squared (hn : z ≤ n) (hu : n < N) :
    4*ε^3 * instrument J l T n (M.squared (h+b) c f) ≤
    ceiling A z N b h T d q η δ ε C ρ θ := by
  let s := J.safe n hn hu
  have : NeZero n := ⟨(R.wz.trans_le hn).ne'⟩
  have cond : z ≤ n ∧ n < N := ⟨hn,hu⟩
  simp only [instrument,dite_eq_left cond]
  exact (center_square (T:=T) s (locate hu.le) (locate (show n+1≤N from hu))
    c f l.small norm l.scale (R.raised hn hu) rfl (locate_next _ _)
    R.hq R.lo (R.side_ticket hn hu) (ready s l)).trans
    (cost_le R hn hu s T l.scale l.small)

include R norm in
theorem observe_squared :
    4*ε^3 * observe J l T (M.squared (h+b) c f) ≤
    ↑(N-z:ℕ) * ceiling A z N b h T d q η δ ε C ρ θ := by
  rw [observe,mul_sum,← nsmul_eq_mul,← Nat.card_Ico (a:=z) (b:=N),← sum_const]
  exact sum_le_sum fun i hi =>
    instrument_squared J l T R norm c f (mem_Ico.mp hi).1 (mem_Ico.mp hi).2


end Slate.Garden
end Response.SATGraph
