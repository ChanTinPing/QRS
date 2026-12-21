module

public import Response.SATGraph.PowerRisk
@[expose] public section

/-! All assumptions of the entropy and marked comparisons hold on
the same window. Each inequality uses the original integer sizes. -/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W


omit [NeZero b] in
theorem license : M.License (h+b) d ρ θ ε K R ε := by
  have ho : Lo R 1 0 := ⟨(zpow_zero _).le⟩
  refine ⟨(W.two.mul W.width.hi).le (W.oldLo.mul W.slack.lo) (by decide),
    W.shift.hi.nn,W.shift.hi.le ho (by decide),?_,(r0 R).le,W.normal,W.clip,
    W.enough,W.tol.hi.nn,W.tol.lo.pos⟩
  intro a
  have h₀ := W.slack.hi.le (W.shift.lo.mul (W.coin a)) (by decide)
  linarith [mul_nonneg W.shift.hi.nn W.slack.hi.nn]

theorem runway : M.Runway z N h d q ε ε := by
  have lo := W.holes.lo.relax (Nat.cast_le.mpr (Nat.le_add_right h 1))
  have hi : Hi R (↑(h+1:ℕ):ℝ) 301 := by
    rw [Nat.cast_add,Nat.cast_one]; exact W.holes.hi.add (uni R)
  have hf := (W.graph_lo le_rfl).mul W.floor.lo
  have hr := hf.sub W.width.hi (by decide)
  refine ⟨W.positive,W.stock_pos le_rfl,W.width.hi.nn,W.floor.lo.pos,
    W.minMass,W.rare,W.tol.hi.nn,W.tol.hi.nn,?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact ((W.two.mul W.width.hi).add ((W.two.mul W.short2).add (uni R))).le
      (lo.mul W.floor.lo) (by decide)
  · exact (W.width.hi.add W.short2).le ((W.stock le_rfl).mul W.floor.lo) (by decide)
  · exact W.width.hi.lt hf (by decide)
  · exact ((hi.add (W.two.mul W.width.hi)).add W.short2).le
      ((hr.sub (uni R) (by decide)).mul W.tol.lo) (by decide)
  · exact (((W.two.mul (W.graph_hi le_rfl)).add hi).mul W.width.hi).le
      (W.tol.lo.mul (lo.mul hr)) (by decide)

theorem prob (hn : z ≤ n) (hu : n < N) :
    M.Safe n (n*b-(h+b)) (h+b) d := by
  refine ⟨(Nat.sub_add_cancel (W.free hn)).symm,
    (M.mass_bad (W.positive.trans_le hn) hu.le (W.stock_pos hn) (Nat.sub_le ..)
      W.width.hi.nn).trans_lt W.rare,?_⟩
  intro a
  rw [Nat.cast_sub (W.free hn),sub_sub_cancel]
  exact ((W.two.mul W.width.hi).add W.width2).le (W.oldLo.mul (W.coin a)) (by decide)

theorem plan (hn : z ≤ n) :
    M.Budget n (n*b-(h+b)) d ε R ε := by
  refine ⟨W.tol.hi.nn,?_,(r0 R).le,W.tol.hi.nn,?_⟩
  · intro a
    rw [Nat.cast_sub (W.free hn),sub_sub_cancel]
    have hm := (uni R).relax (M.p.nonneg a) (max_one M.p a)
    exact (((W.oldHi.mul hm).add (W.two.mul W.width.hi)).add W.width2).le
      ((((W.graph_lo hn).mul (W.coin a)).sub W.width.hi (by decide)).mul W.tol.lo)
      (by decide)
  · intro a
    have hm := (W.stock hn).relax (le_add_of_nonneg_right zero_le_one)
    exact ((W.four.mul (base_hi R)).div
      ((hm.mul (W.coin a)).root (b:=174) (by decide))).le W.tol.lo (by decide)

theorem road : M.Road z N h d ε R ε :=
  ⟨W.warm,fun _ hl hu => W.prob hl hu,fun _ hl _ => W.plan hl⟩

end Window
end Slate.Garden
end Response.SATGraph
