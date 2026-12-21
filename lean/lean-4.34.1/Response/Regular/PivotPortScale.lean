module

public import Response.Regular.PivotScale
public import Response.Regular.PivotFactor
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem supported_limit (p : A → B) (sz : ∀ b, histogram p b = 1 ∨ histogram p b = 2)
    (c : ι → A → ℕ) (u : ι → B → ℕ)
    (eq : ∀ᶠ i in l, ∀ a, histogram p (p a) * c i a = 2*u i (p a))
    (z : B) (one : histogram p z = 1) (S : Finset B)
    (two : ∀ b ∈ S, histogram p b = 2)
    (zero : ∀ᶠ i in l, ∀ b, b ≠ z → b ∉ S → u i b = 0)
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop) (hz : Tendsto (fun i => u i z) l atTop)
    {q : B → ℝ} (pos : ∀ b ∈ S, 0 < q b)
    (share : ∀ b ∈ S, Tendsto (fun i => (u i b:ℝ) / N i) l (𝓝 (q b))) :
    Tendsto (fun i => scale (m i) (u i) / scale (m i*2) (c i) / √(N i:ℝ)^S.card)
      l (𝓝 (∏ b ∈ S, (√(2*π)*√(q b)))) := by
  have t := tendsto_finsetProd S fun b h =>
    correction_scaled (t:=fun i => u i b) hn (share b h) (pos b h)
  have f := (correction_double hz).div (correction_double hm) (by positivity)
  rw [div_self (by positivity : √(2:ℝ) ≠ 0)] at f
  have g := f.mul t
  rw [one_mul] at g
  refine g.congr' ?_
  filter_upwards [eq,zero] with i e a
  rw [supported p sz _ _ e z one S two a]
  simp only [Pi.div_apply,prod_div_distrib,prod_const,mul_div_assoc]

end Response.Regular.Pivot
