module

public import Response.SATGraph.Screens
public import Response.SATGraph.Recenter
@[expose] public section

/-!
# The empirical message tables at a fixed public observation

The posterior is arbitrary on its *true* public cell. In particular
the stock estimate is valid after conditioning on all pin answers, with
no averaged loss for a small denominator.
-/

open scoped Classical
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H)

def Near (ρ : ℝ) : Prop :=
  ∀ (w : B.Hidden) (a : Bool × A),
    |((B.state w).stock a:ℝ) - H * B.p.w a.2| ≤ H*ρ

omit [Fintype Y] in
theorem near_of_band {d : ℝ} {N : ℕ} (hn : N = m+H)
    (band : ∀ z, B.event z → Band B.p N d (pile (B.left z.1)) ∧
      Band B.p N d (pile (B.right z.1)) ∧ Band B.p m d (pile z.2))
    (hs : ∀ a, 2*d+h ≤ ((N:ℝ)-m)*B.p.w a)
    {ρ : ℝ} (hr : 2*d ≤ H*ρ) : B.Near ρ := by
  rintro ⟨⟨⟨z,u⟩,hu⟩,P,hP⟩ a
  obtain ⟨h₁,h₂,h₃⟩ := band (z,u) hu
  have hq := (tally_band h₁ h₂ h₃ hs a).2
  have hi : (N:ℝ)-m = H := by rw [hn,Nat.cast_add,add_sub_cancel_left]
  rw [hi] at hq
  change |(P.stock a:ℝ) - H*B.p.w a.2| ≤ H*ρ
  rw [hP]
  exact hq.trans hr

variable (y : B.Row) (u : Probe.Law (B.Inside y))

def letters (w : B.Inside y) := B.tags w.val

def empirical (s : Bool) (i : Fin H) :=
  push u (fun w => (B.letters y w (site y.val.2 (B.numbering y) s i)).2)

theorem empirical_eq (s : Bool) (i : Fin H) (a : A) :
    (B.empirical y u s i).w a = prob u ((B.table y).tests (B.letters y) (i,s,a)) := by
  let loc := site y.val.2 (B.numbering y) s i
  have ha (w : B.Inside y) : (B.letters y w loc).1 = s :=
    (side_eq (B.left (B.raw w.val)) (B.right (B.raw w.val)) loc).trans
      ((B.numbering y s i).property.1)
  unfold empirical push mix prob
  apply congrArg (avg u)
  funext w
  change (atom (B.letters y w loc).2).w a =
    (Tables.colour (B.letters y) (loc,(s,a))).bit w
  simp [atom,Tables.colour,Prod.ext_iff,ha]

variable [NeZero H] {ρ θ : ℝ}

theorem ready (he : B.Near ρ) (a : Bool × A) (w : B.Inside y) :
    |available ((B.table y).tests (B.letters y)) a w - B.power a| ≤ ρ := by
  rw [Tables.available_eq _ _ w (B.state w.val) (B.shared y w) a,Fintype.card_fin,power]
  have hp : 0 < (H:ℝ) := by exact_mod_cast NeZero.pos H
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [mul_comm ρ]
  exact he w.val a

theorem upper (he : B.Near ρ) (s : Bool) (a : A) :
    avg (uniform (Fin H)) (fun i => (B.empirical y u s i).w a) ≤ B.p.w a + ρ := by
  simp only [empirical_eq,prob]
  rw [Probe.swap]
  have hh (w : B.Inside y) :
      available ((B.table y).tests (B.letters y)) (s,a) w ≤ B.p.w a + ρ := by
    simpa only [add_comm,power] using
      sub_le_iff_le_add.mp (abs_le.mp (B.ready y he (s,a) w)).2
  exact (Probe.mono u hh).trans_eq (avg_const _ _)

structure Cover (ρ θ : ℝ) : Prop where
  near : B.Near ρ
  lo : 0 ≤ θ
  hi : θ ≤ 1
  ok : ∀ a, (1-θ)*(B.p.w a+ρ) ≤ B.p.w a

variable (v : B.Cover ρ θ)

include v in
theorem room_at (s : Bool) : Centered.Room (uniform (Fin H)) B.p (B.empirical y u s) θ :=
  ⟨v.lo,v.hi,fun a => (mul_le_mul_of_nonneg_left (B.upper y u v.near s a)
    (sub_nonneg.mpr v.hi)).trans (v.ok a)⟩

def centered (s : Bool) := Centered.correct (uniform (Fin H)) B.p (B.empirical y u s) θ
  (B.room_at y u v s)

theorem close (a : Bool × A) (i : Fin H) :
    |prob u ((B.table y).tests (B.letters y) (i,a)) -
      ((B.centered y u v a.1).row i).w a.2| ≤ θ := by
  rw [← B.empirical_eq y u a.1 i a.2]
  exact Centered.distance _ _ _ _ (B.room_at y u v a.1) i a.2


end Response.SATGraph.Bipartite.Stage
