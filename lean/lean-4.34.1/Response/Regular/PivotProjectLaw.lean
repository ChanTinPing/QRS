module

public import Response.Regular.PivotShift
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n N : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def project (f : X → Fin (n+1) → A × A) (u : X → ℝ) (a : A × A) :=
  (∑ x, u x * siteCount f a.1 a.2 x) / ((n+1:ℕ):ℝ)

variable {ι : Type*} {l : Filter ι} {M : ι → ℕ}

theorem close_of_scaled (hn : Tendsto M l atTop) {s : ι → ℝ} {b c : ℝ}
    (h : Tendsto (fun i => √(M i:ℝ)*(s i-b)) l (𝓝 c)) : Tendsto s l (𝓝 b) := by
  have t := h.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have a := t.add_const b
  rw [zero_add] at a
  refine a.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity : √(M i:ℝ) ≠ 0),
    sub_add_cancel]

include g

theorem projected_delta (t : ι → X → ℕ) {u : X → ℝ}
    (dx : ∀ x, Tendsto (fun i => √(M i:ℝ)*(freq (M i) (t i) x-p x)) l (𝓝 (u x)))
    (a : A × A) :
    Tendsto (fun i => √(M i:ℝ)*(exposure f (M i) (t i) a-H a.1 a.2))
      l (𝓝 (project f u a)) := by
  let S := siteCount f a.1 a.2
  have h := (tendsto_finsetSum univ (fun x _ => (dx x).mul_const (S x))).div_const ((n+1:ℕ):ℝ)
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have e := table_entry (tally f (t i) (M i) g.hd) a.1 a.2
  have r := table_entry g.law a.1 a.2
  change (∑ x, √(M i:ℝ)*(freq (M i) (t i) x-p x)*S x) / _ = _
  simp only [S,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,e,r]
  rw [← mul_sub,exposure]
  have z : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

def form (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) (u : X → ℝ) :=
  -(∑ x, u x ^ 2/(2*p x)) + ((n+1:ℕ):ℝ)/2 *
    ∑ a, project f u a ^ 2/(2*H a.1 a.2)

theorem shifted (t : ι → X → ℕ) (hn : Tendsto M l atTop)
    (size : ∀ᶠ i in l, ∑ x, t i x = M i)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) a.swap)
    (u : X → ℝ)
    (dx : ∀ x, Tendsto (fun i => √(M i:ℝ)*(freq (M i) (t i) x-p x)) l (𝓝 (u x))) :
    Tendsto (fun i => action (M i) (t i) -
      action (M i*(n+1)) (joinedCounts f (t i)) / 2 -
      M i * (z-((n+1:ℕ):ℝ)/2*q)) l (𝓝 (form f p H u)) :=
  local_shift g t hn size sym u (project f u) (fun x => close_of_scaled hn (dx x))
    (fun a => close_of_scaled hn (projected_delta g t dx a)) dx (projected_delta g t dx)

end Response.Regular.Pivot
