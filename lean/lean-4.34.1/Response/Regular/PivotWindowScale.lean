module

public import Response.Regular.PivotRelative
public import Response.Regular.MeshOffset
@[expose] public section

open Real Finset Filter Topology
noncomputable section
namespace Response.Regular.Pivot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)
    {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {o : A} (h : Lone H o)

def leadingTerm (N m : ℕ) (f : X → Fin (n+1) → A × A) (t : X → ℕ) (r : ℕ) :=
  coefficient m N Prod.swap f t /
    exp (action N t - action (m*2) (joinedCounts f t)/2) * √(N:ℝ)^r

include g h in
theorem moving_prefactor (t : ι → X → ℕ) (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (size : ∀ᶠ i in l, ∑ x, t i x = N i)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) a.swap)
    {r : ℕ} (dim : Fintype.card X = r + (active H).card + 1)
    (close : ∀ x, Tendsto (fun i => freq (N i) (t i) x) l (𝓝 (p x))) :
    Tendsto (fun i => leadingTerm (N i) (m i) f (t i) r) l (𝓝 (prefactor (n+1) p H)) := by
  have sz : ∀ᶠ i in l, ∑ a, joinedCounts f (t i) a = m i*2 := by
    filter_upwards [size,slots] with i a b
    rw [joined_size,a,b]
  have entry (a : A × A) : Tendsto (fun i => (joinedCounts f (t i) a:ℝ) / N i) l
      (𝓝 (((n+1:ℕ):ℝ)*H a.1 a.2)) := by
    rw [← table_entry g.law]
    refine (tendsto_finsetSum univ (fun x _ => (close x).mul_const
      (siteCount f a.1 a.2 x))).congr' ?_
    exact Eventually.of_forall fun i => by
      simp only [joinedCounts,freq,Nat.cast_sum,Nat.cast_mul,sum_div,div_mul_eq_mul_div,
        ← Mesh.Chart.counts]
  have u : Tendsto (fun i => collapsed Prod.swap (joinedCounts f (t i)) (label Prod.swap (o,o))) l
      atTop := by
    have a := (entry (o,o)).pos_mul_atTop (mul_pos (by positivity) h.1)
      (tendsto_natCast_atTop_atTop.comp hn)
    have w : Tendsto (fun i => joinedCounts f (t i) (o,o)) l atTop := by
      apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
      refine a.congr' ?_
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
      exact div_mul_cancel₀ _ (by positivity)
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [sz,sym,w.eventually (eventually_ge_atTop (2*j))] with i s y b
    have e := (orbit_laws Prod.swap_swap _ s y (o,o) (lone_count g h (t i))).1 (o,o)
    rw [label_size Prod.swap_swap,ite_eq_left (show (o,o) = (o,o).swap from rfl)] at e
    omega
  refine leading Prod.swap_swap f t hn hm size slots (o,o) rfl
    (Eventually.of_forall fun i => lone_count g h (t i)) sym g.pos close
    (active H) (fun _ hb => (mem_filter.mp hb).2.1)
    (by filter_upwards [sz,sym] with i a y; exact absent_class g h _ a y) u
    (q:=fun b => ((n+1:ℕ):ℝ)*H (rep b).1 (rep b).2)
    (fun b hb => mul_pos (by positivity) (mem_filter.mp hb).2.2) ?_ dim
  intro b hb
  refine (entry (rep b)).congr' ?_
  filter_upwards [sz,sym] with i s y
  have e := (orbit_laws Prod.swap_swap _ s y (o,o) (lone_count g h (t i))).1 (rep b)
  rw [rep_label,(mem_filter.mp hb).2.1] at e
  rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e]

end Response.Regular.Pivot
