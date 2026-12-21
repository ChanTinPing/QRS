module

public import Response.Regular.PivotLone
public import Response.Regular.PivotActive
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)
    {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {o : A} (h : Lone H o)

def prefactor (d : ℕ) (p : X → ℝ) (H : A → A → ℝ) :=
  (√(2*π) / ∏ x, (√(2*π)*√(p x))) *
    ∏ b ∈ active H, (√(2*π)*√((d:ℝ)*H (rep b).1 (rep b).2))

include g h in
set_option maxHeartbeats 600000 in
theorem gaussian_point (t : ι → X → ℕ)
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (size : ∀ᶠ i in l, ∑ x, t i x = N i)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) a.swap)
    {r : ℕ} (dim : Fintype.card X = r + (active H).card + 1)
    (u : X → ℝ)
    (dx : ∀ x, Tendsto (fun i => √(N i:ℝ)*(freq (N i) (t i) x-p x)) l (𝓝 (u x))) :
    Tendsto (fun i => coefficient (m i) (N i) Prod.swap f (t i) /
      exp (N i * (z-((n+1:ℕ):ℝ)/2*q)) * √(N i:ℝ)^r) l
      (𝓝 (prefactor (n+1) p H * exp (form f p H u))) := by
  have sz : ∀ᶠ i in l, ∑ a, joinedCounts f (t i) a = m i*2 := by
    filter_upwards [size,slots] with i a b
    rw [joined_size,a,b]
  have front := leading Prod.swap_swap f t hn hm size slots (o,o) rfl
    (Eventually.of_forall fun i => lone_count g h (t i)) sym g.pos
    (fun x => close_of_scaled hn (dx x)) (active H) (fun _ hb => (mem_filter.mp hb).2.1)
    (by filter_upwards [sz,sym] with i a y; exact absent_class g h _ a y)
    (self_live g h t hn sz sym dx)
    (q:=fun b => ((n+1:ℕ):ℝ)*H (rep b).1 (rep b).2)
    (fun b hb => mul_pos (by positivity) (mem_filter.mp hb).2.2)
    (active_share g h t hn sz sym dx) dim
  have back := (Real.continuous_exp.tendsto _).comp (shifted g t hn size sym u dx)
  refine (front.mul back).congr' ?_
  filter_upwards [slots] with i e
  simp only [Function.comp_apply,e]
  simp only [exp_sub]
  field_simp

end Response.Regular.Pivot
