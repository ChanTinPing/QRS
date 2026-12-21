module

public import Response.Regular.Decay
public import Response.Regular.Speed
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def endpoint (r : ℕ) (c : ℝ) := (1-c/(r-1:ℝ))/r

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ}

theorem inverse_size (hr : Tendsto r f atTop) :
    Tendsto (fun i => (r i:ℝ)⁻¹) f (𝓝 0) :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).inv_tendsto_atTop

theorem large_size (hr : Tendsto r f atTop) : ∀ᶠ i in f, 1 < (r i:ℝ) :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).eventually (eventually_gt_atTop 1)

theorem rescaled_wild (hr : Tendsto r f atTop) (c : ℝ) :
    Tendsto (fun i => r i*(1-r i*endpoint (r i) c)) f (𝓝 c) := by
  have g := (tendsto_const_nhds (x:=c) (f:=f)).div ((inverse_size hr).const_sub 1) (by norm_num)
  norm_num at g
  refine g.congr' ?_
  filter_upwards [large_size hr] with i p
  have a : 0 < (r i:ℝ) := by linarith
  have b : 0 < (r i:ℝ)-1 := by linarith
  have k : 0 < 1-(r i:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ p)
  simp only [Pi.div_apply,endpoint]
  field_simp
  ring

theorem endpoint_decay (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (c : ℝ) (n : ℕ) :
    Tendsto (fun i => (r i:ℝ)^(2*n)*(1-n*endpoint (r i) c)^(j i)) f (𝓝 1) := by
  have g := rescaled_wild hr c
  refine avoid_limit hr hj (fun i => n*endpoint (r i) c) n ?_ ?_
  · have u := ((g.mul (inverse_size hr)).const_sub 1).const_mul (n:ℝ)
    norm_num at u
    refine u.congr' ?_
    filter_upwards [large_size hr] with i p
    have a : 0 < (r i:ℝ) := by linarith
    field_simp; ring
  · have u := (g.mul (log_ratio hr)).const_mul (-(n:ℝ))
    norm_num at u
    refine u.congr' ?_
    filter_upwards [large_size hr] with i p
    have a : 0 < (r i:ℝ) := by linarith
    field_simp; ring

theorem scaled_terms (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (c : ℝ) :
    Tendsto (fun i => r i * term₁ (endpoint (r i) c) (r i) (j i)) f (𝓝 1) ∧
    Tendsto (fun i => (r i:ℝ)^2 * term₂ (endpoint (r i) c) (r i) (j i)) f (𝓝 (1/2)) ∧
    Tendsto (fun i => (r i:ℝ)^2 * term₃ (endpoint (r i) c) (r i) (j i)) f (𝓝 0) := by
  have a := inverse_size hr
  refine ⟨?_,?_,?_⟩
  · refine (endpoint_decay hr hj c 1).congr' ?_
    filter_upwards with i
    norm_num [term₁]
    ring
  · have h := (((a.const_sub 1).mul (endpoint_decay hr hj c 2))).div_const 2
    norm_num at h
    refine h.congr' ?_
    filter_upwards [large_size hr] with i p
    have b : 0 < (r i:ℝ) := by linarith
    simp only [term₂]
    field_simp
  · have h := (((a.mul (a.const_sub 1)).mul ((a.const_mul 2).const_sub 1)).mul
      (endpoint_decay hr hj c 3)).div_const 6
    norm_num at h
    refine h.congr' ?_
    filter_upwards [large_size hr] with i p
    have b : 0 < (r i:ℝ) := by linarith
    simp only [term₃]
    field_simp

theorem endpoint_zero (hr : Tendsto r f atTop) (c : ℝ) :
    Tendsto (fun i => endpoint (r i) c) f (𝓝 0) := by
  have g := (((rescaled_wild hr c).mul (inverse_size hr)).const_sub 1).mul (inverse_size hr)
  norm_num at g
  refine g.congr' ?_
  filter_upwards [large_size hr] with i p
  have a : 0 < (r i:ℝ) := by linarith
  field_simp; ring

theorem scaled_speed (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (c : ℝ) :
    Tendsto (fun i => (r i:ℝ)*(r i-1:ℝ)*speed (endpoint (r i) c) (j i)) f (𝓝 0) := by
  have a := inverse_size hr
  have x := ((hj.mul a).add ((log_ratio hr).const_mul 2))
  have p := endpoint_zero hr c
  have h := ((x.mul (a.const_sub 1)).mul (endpoint_decay hr hj c 2)).div
    ((p.const_mul 2).const_sub 1) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [large_size hr,p.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i l m
  have b : 0 < (r i:ℝ) := by linarith
  have k : 0 < 1-2*endpoint (r i) c := by linarith
  simp only [Pi.div_apply,speed]
  cases j i with
  | zero => push_cast; field_simp; ring
  | succ n =>
    rw [pow_succ,Nat.succ_sub_one]
    field_simp
    ring

end Response.Regular
