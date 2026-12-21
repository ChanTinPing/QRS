module

public import Response.Regular.PivotSupport
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)
    {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {o : A} (h : Lone H o)
    (t : ι → X → ℕ) (hn : Tendsto N l atTop)
    (sz : ∀ᶠ i in l, ∑ a, joinedCounts f (t i) a = m i*2)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) a.swap)
    {u : X → ℝ}
    (dx : ∀ x, Tendsto (fun i => √(N i:ℝ)*(freq (N i) (t i) x-p x)) l (𝓝 (u x)))

include g h hn sz sym dx

omit h sz sym in
theorem slot_limit (a : A × A) :
    Tendsto (fun i => (joinedCounts f (t i) a:ℝ) / N i) l
      (𝓝 (((n+1:ℕ):ℝ)*H a.1 a.2)) := by
  refine ((close_of_scaled hn (projected_delta g t dx a)).const_mul ((n+1:ℕ):ℝ)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [exposure,freq,Nat.cast_mul]
  field_simp

theorem active_share (b : Orbit A) (hb : b ∈ active H) :
    Tendsto (fun i => (collapsed Prod.swap (joinedCounts f (t i)) b:ℝ) / N i) l
      (𝓝 (((n+1:ℕ):ℝ)*H (rep b).1 (rep b).2)) := by
  refine (slot_limit g t hn dx (rep b)).congr' ?_
  filter_upwards [sz,sym] with i size y
  have e := (orbit_laws Prod.swap_swap _ size y (o,o) (lone_count g h (t i))).1 (rep b)
  rw [rep_label,(mem_filter.mp hb).2.1] at e
  rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e]

theorem self_live :
    Tendsto (fun i => collapsed Prod.swap (joinedCounts f (t i)) (label Prod.swap (o,o))) l
      atTop := by
  have a := (slot_limit g t hn dx (o,o)).pos_mul_atTop
    (mul_pos (by positivity) h.1) (tendsto_natCast_atTop_atTop.comp hn)
  have w : Tendsto (fun i => joinedCounts f (t i) (o,o)) l atTop := by
    apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
    refine a.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ (by positivity)
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [sz,sym,w.eventually (eventually_ge_atTop (2*j))] with i size y bound
  have e := (orbit_laws Prod.swap_swap _ size y (o,o) (lone_count g h (t i))).1 (o,o)
  rw [label_size Prod.swap_swap,ite_eq_left (show (o,o) = (o,o).swap from rfl)] at e
  omega

end Response.Regular.Pivot
