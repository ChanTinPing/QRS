module

public import ZigzagHighPlacementPair
public import ZigzagSparseRate
@[expose] public section

/-! Rates of the actual small-occupancy placement error. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def highPlacementError (x k b j K : ℕ) : ℝ :=
  let t := 2*(topTilt x k b)^2
  2*(((b*j:ℕ):ℝ)+K)*K/x+3*t*(((b*j:ℕ):ℝ)+K)+t^2*x

theorem highPlacementError_mono {x k b j J K : ℕ} (h : j ≤ J) :
    highPlacementError x k b j K ≤ highPlacementError x k b J K := by
  unfold highPlacementError
  push_cast
  gcongr

theorem highPlacementError_zero {x k b J K : ℕ → ℕ} {δ ζ : ℝ}
    (xlarge : Tendsto x atTop atTop) (hb : OrderAt x (fun i => (b i:ℝ)) 0)
    (hβ : OrderAt x (fun i => topTilt (x i) (k i) (b i)) (-δ))
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ))
    (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (zk : ζ < δ) (zh : ζ < 1/2) :
    Tendsto (fun i => highPlacementError (x i) (k i) (b i) (J i) (K i)) atTop (𝓝 0) := by
  let X := OrderAt.base xlarge
  let B := (hb.mul hJ).add hK xlarge
  let T := (OrderAt.fixed xlarge (by norm_num : (0:ℝ)<2)).mul (hβ.nat 2)
  have d := (((OrderAt.fixed xlarge (by norm_num : (0:ℝ)<2)).mul B).mul hK).div X
  have e := ((OrderAt.fixed xlarge (by norm_num : (0:ℝ)<3)).mul T).mul B
  have f := (T.nat 2).mul X
  have hd := d.zero xlarge (by
    simp only [zero_add,sub_lt_zero]
    have h : max (1-δ) ζ < 1-ζ := max_lt (by linarith) (by linarith)
    linarith)
  have he := e.zero xlarge (by
    simp only [zero_add,Nat.cast_ofNat]
    have h : max (1-δ) ζ < 2*δ := max_lt (by linarith) (by linarith)
    linarith)
  have hf := f.zero xlarge (by norm_num; linarith)
  simpa only [highPlacementError,Nat.cast_mul,add_zero] using (hd.add he).add hf

end Response.Zigzag.Replica.FibreRepair
