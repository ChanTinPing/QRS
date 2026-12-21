module

public import Response.Regular.PivotBase
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n N : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def exposure (f : X → Fin (n+1) → A × A) (N : ℕ) (t : X → ℕ) :=
  freq (N*(n+1)) (joinedCounts f t)

include g in
theorem exact_shift (t : X → ℕ) (size : ∑ x, t x = N) (hn : 0 < N)
    (sym : ∀ a, joinedCounts f t a = joinedCounts f t a.swap) :
    action N t - action (N*(n+1)) (joinedCounts f t) / 2 -
      N * (z-((n+1:ℕ):ℝ)/2*q) =
      -(N * ∑ x, cost (freq N t x) (p x)) +
      ((n+1:ℕ):ℝ)/2 * (N * ∑ a, cost (exposure f N t a) (H a.1 a.2)) := by
  have a := cost_difference g (freq N t) (exposure f N t)
    (freq_sum size hn) (tally f t N g.hd)
    (fun i j => by rw [exposure,freq,freq,sym (i,j)]; rfl)
  have e : ∑ i, joinedCounts f t i = N*(n+1) := by rw [joined_size,size]
  rw [action_ent size hn,action_ent e (by positivity),Nat.cast_mul]
  unfold exposure at *
  linarith only [congrArg (fun r => (N:ℝ)*r) a]

variable {ι : Type*} {l : Filter ι} {M : ι → ℕ}

include g in
theorem local_shift (t : ι → X → ℕ) (hn : Tendsto M l atTop)
    (size : ∀ᶠ i in l, ∑ x, t i x = M i)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) a.swap)
    (u : X → ℝ) (v : A × A → ℝ)
    (close : ∀ x, Tendsto (fun i => freq (M i) (t i) x) l (𝓝 (p x)))
    (near : ∀ a : A × A, Tendsto (fun i => exposure f (M i) (t i) a) l (𝓝 (H a.1 a.2)))
    (dx : ∀ x, Tendsto (fun i => √(M i:ℝ)*(freq (M i) (t i) x-p x)) l (𝓝 (u x)))
    (dy : ∀ a : A × A, Tendsto (fun i => √(M i:ℝ)*(exposure f (M i) (t i) a-H a.1 a.2))
      l (𝓝 (v a))) :
    Tendsto (fun i => action (M i) (t i) -
      action (M i*(n+1)) (joinedCounts f (t i)) / 2 -
      M i * (z-((n+1:ℕ):ℝ)/2*q)) l
      (𝓝 (-(∑ x, u x ^ 2/(2*p x)) + ((n+1:ℕ):ℝ)/2 * ∑ a, v a ^ 2/(2*H a.1 a.2))) := by
  have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
  have a := divergence_limit (u:=fun i => freq (M i) (t i)) close
    (fun x => (g.pos x).le) (fun x h => ((g.pos x).ne' h).elim) dx
  have b := divergence_limit (u:=fun i => exposure f (M i) (t i))
    (p:=fun a => H a.1 a.2) near (fun a =>
      table_pos g.law hd (fun x => (g.pos x).le) _ _) (fun a h =>
      Eventually.of_forall fun i => table_support (tally f (t i) (M i) g.hd) g.law g.pos hd h) dy
  refine (a.neg.add (b.const_mul _)).congr' ?_
  filter_upwards [size,sym,hn.eventually (eventually_gt_atTop 0)] with i s y h
  exact (exact_shift g _ s h y).symm

end Response.Regular.Pivot
