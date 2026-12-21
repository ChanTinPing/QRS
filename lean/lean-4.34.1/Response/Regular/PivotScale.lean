module

public import Response.Regular.PivotStirling
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {ι : Type*} {l : Filter ι} {N t : ι → ℕ} {p : ℝ}

theorem correction_scaled (hn : Tendsto N l atTop)
    (ht : Tendsto (fun i => (t i:ℝ) / N i) l (𝓝 p)) (hp : 0 < p) :
    Tendsto (fun i => correction (t i) / √(N i:ℝ)) l (𝓝 (√(2*π)*√p)) := by
  have large := ht.pos_mul_atTop hp (tendsto_natCast_atTop_atTop.comp hn)
  have g : Tendsto (fun i => (t i:ℝ)) l atTop := by
    refine large.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ (by positivity)
  have z : Tendsto t l atTop := tendsto_natCast_atTop_iff.mp g
  refine ((correction_limit.comp z).mul ht.sqrt).congr' ?_
  filter_upwards [z.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,sqrt_div (by positivity : 0 ≤ (t i:ℝ))]
  have r : 0 < √(t i:ℝ) := by positivity
  field_simp

theorem correction_double (hn : Tendsto N l atTop) :
    Tendsto (fun i => correction (2*N i) / correction (N i)) l (𝓝 (√2)) := by
  have t : Tendsto (fun i => ((2*N i:ℕ):ℝ) / N i) l (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)]
  have g := correction_scaled (t:=fun i => 2*N i) hn t (by norm_num)
  have v : √(2*π) ≠ 0 := by positivity
  have e := g.div (correction_limit.comp hn) v
  rw [mul_comm (√(2*π)), mul_div_cancel_right₀ _ v] at e
  refine e.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply,Function.comp_apply]
  have z : 0 < √(N i:ℝ) := by positivity
  field_simp

variable {X : Type} [Fintype X]

theorem scale_limit (hn : Tendsto N l atTop) {s : ι → X → ℕ} {q : X → ℝ} (S : Finset X)
    (ht : ∀ a ∈ S, Tendsto (fun i => (s i a:ℝ) / N i) l (𝓝 (q a)))
    (pos : ∀ a ∈ S, 0 < q a) (zero : ∀ᶠ i in l, ∀ a, a ∉ S → s i a = 0) :
    Tendsto (fun i => scale (N i) (s i) * (√(N i:ℝ))^S.card / √(N i:ℝ)) l
      (𝓝 (√(2*π) / ∏ a ∈ S, (√(2*π)*√(q a)))) := by
  have y := tendsto_finsetProd S fun a h =>
    correction_scaled (t:=fun i => s i a) hn (ht a h) (pos a h)
  have z : 0 < ∏ a ∈ S, (√(2*π)*√(q a)) :=
    prod_pos fun a h => mul_pos (by positivity) (sqrt_pos_of_pos (pos a h))
  refine ((correction_limit.comp hn).div y z.ne').congr' ?_
  filter_upwards [zero] with i h
  have e : (∏ a ∈ S, correction (s i a)) = ∏ a, correction (s i a) :=
    prod_subset (subset_univ _) (fun a _ ha => by rw [h a ha,correction_zero])
  simp only [Pi.div_apply,Function.comp_apply,prod_div_distrib,prod_const,e,scale]
  simp only [div_eq_mul_inv,
    mul_inv,inv_inv]
  ring

end Response.Regular.Pivot
