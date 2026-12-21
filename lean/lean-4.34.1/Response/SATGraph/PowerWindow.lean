module

public import Response.SATGraph.PowerOrder
public import Response.SATGraph.ChannelBound
@[expose] public section

/-!
# An ample power window

All powers over the growth parameter have slack. No implicit
alphabet-dependent estimate is used on an unbounded observation space.
-/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite


structure Scale (R x : ℝ) (j : ℤ) : Prop where
  hi : Hi R x j
  lo : Lo R x j

structure Window {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {b : ℕ} (M : Garden A X D b) (R : ℝ) (N z h T : ℕ)
    (d ε ρ θ q K : ℝ) : Prop where
  big : 32 ≤ R
  thin : Hi R (exp (-R)) (-1000)
  main : Scale R N 400
  start : Scale R z 350
  holes : Scale R h 300
  pins : Scale R T 270
  width : Scale R d 205
  tol : Scale R ε (-32)
  slack : Scale R ρ (-60)
  shift : Scale R θ (-50)
  floor : Scale R q (-1)
  alphabet : Hi R (Fintype.card A) 1
  labels : Hi R (Fintype.card D) 1
  length : Hi R b 1
  minMass : ∀ a, q ≤ M.p.w a
  normal : ∀ w : Fin (b+b) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ R
  short : ∀ w : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ R
  clip : R ≤ K
  enough : (↑(h+b:ℕ):ℝ)^(b+b) ≤ K
  simple : Hi R (Response.SATGraph.price K ε) 5
  modest : Hi R (Response.SATGraph.price R ε) 5

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W

omit [NeZero b] in
theorem small {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ 32) : Hi R x 1 :=
  (base_hi R).relax hx (hi.trans W.big)

omit [NeZero b] in
theorem two : Hi R 2 1 := W.small (by norm_num) (by norm_num)

omit [NeZero b] in
theorem three : Hi R 3 1 := W.small (by norm_num) (by norm_num)

omit [NeZero b] in
theorem four : Hi R 4 1 := W.small (by norm_num) (by norm_num)

omit [NeZero b] in
theorem width2 : Hi R (↑(b+b:ℕ):ℝ) 2 := by
  rw [Nat.cast_add]; exact W.length.add W.length

omit [NeZero b] in
theorem short2 : Hi R (↑(b+b-1:ℕ):ℝ) 2 :=
  W.width2.relax (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))

omit [NeZero b] in
theorem oldHi : Hi R (↑(h+b:ℕ):ℝ) 301 := by
  rw [Nat.cast_add]; exact W.holes.hi.add W.length

omit [NeZero b] large in
theorem oldLo : Lo R (↑(h+b:ℕ):ℝ) 300 :=
  W.holes.lo.relax (Nat.cast_le.mpr (Nat.le_add_right _ _))

omit [NeZero b] in
theorem warm : z ≤ N := Nat.cast_le (α:=ℝ) |>.mp (W.start.hi.le W.main.lo (by decide))

omit [NeZero b] in
theorem positive : 0 < z := Nat.cast_pos (α:=ℝ) |>.mp W.start.lo.pos

omit [NeZero b] in
theorem big_graph : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp W.main.lo.pos

omit [NeZero b] large in
theorem middle_lo (hn : z ≤ n) : Lo R (n:ℝ) 350 :=
  W.start.lo.relax (Nat.cast_le.mpr hn)

omit [NeZero b] large in
theorem middle_hi (hn : n ≤ N) : Hi R (n:ℝ) 400 :=
  W.main.hi.relax (by positivity) (Nat.cast_le.mpr hn)

omit [NeZero b] in
theorem graph_hi (hn : n ≤ N) : Hi R (↑(n*b:ℕ):ℝ) 401 := by
  rw [Nat.cast_mul]; exact (W.middle_hi hn).mul W.length

omit large in
theorem graph_lo (hn : z ≤ n) : Lo R (↑(n*b:ℕ):ℝ) 350 :=
  W.start.lo.relax (Nat.cast_le.mpr (hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos b))))

theorem free (hn : z ≤ n) : h+b ≤ n*b :=
  Nat.cast_le (α:=ℝ) |>.mp <| W.oldHi.le (W.graph_lo hn) (by decide)

theorem stock (hn : z ≤ n) : Lo R (↑(n*b-(h+b):ℕ):ℝ) 349 := by
  rw [Nat.cast_sub (W.free hn)]
  exact (W.graph_lo hn).sub W.oldHi (by decide)

theorem stock_pos (hn : z ≤ n) : 0 < n*b-(h+b) :=
  Nat.cast_pos (α:=ℝ) |>.mp (W.stock hn).pos

omit [NeZero b] large in
theorem coin (a : A) : Lo R (M.p.w a) (-1) := W.floor.lo.relax (W.minMass a)

end Window
end Slate.Garden
end Response.SATGraph
