module

public import SATMidShape
public import Response.SATModel.Hull
@[expose] public section

/-! Low-price sign on the full intermediate interval for the selected prior. -/

noncomputable section
namespace Response.SAT.Shape.Mid
open Observation
open SATModel.Boundary (rate rate_pos in_box regular stationary)
local notation "P" => SATModel.Boundary.prior

theorem mid_initial {ν : ChannelLaw} (hcal : Calibrated P ν) (hM : 0.315 ≤ mixed ν 2 0)
    (t : ℕ) : deficit ν t 0 ≤ 0.2665 := by
  have h := Frame.four_box in_box
  have hc := paired_moment hcal h.pos 1 t
  unfold deficit
  rw [sub_le_comm,le_div_iff₀ hc,mean hcal]
  match t with
  | 0 => linarith only [hM,h.first]
  | 1 =>
    have h₁ := (SATModel.Field.Mesh.anchors in_box 0).1
    have h₂ := (SATModel.Field.Mesh.anchors in_box 1).2
    have h₃ := (SATModel.Field.Mesh.anchors in_box 2).1
    change (4291990799:ℝ) ≤ 10^10 * prior P 1 at h₁
    change 10^10 * prior P 2 ≤ (2672628638:ℝ) at h₂
    change (1918211014:ℝ) ≤ 10^10 * prior P 3 at h₃
    linarith only [hM,h₁,h₂,h₃,first_column hcal]
  | k+2 =>
    have hn := paired_moment hcal h.pos 1 (k+2)
    rw [mean hcal] at hn
    linarith only [hn,shift h k,jensen hcal (k+2)]

variable {ν : ChannelLaw}

theorem mid_pair_bound {μ : ChannelLaw} (hm : Calibrated P μ) (hn : Calibrated P ν)
    (hu : Revealing μ) (hb : 0.315 ≤ mixed ν 2 0) :
    ∑' i, pairWeight μ ν i ≤ 0.83*gap μ ν + 3.17*gap ν μ := by
  have hr := regular
  have h := Frame.four_box in_box
  let f (i : ℕ × ℕ) := 0.83*drift μ ν i + 3.17*drift ν μ i - pairWeight μ ν i
  have ht : HasSum f (0.83*gap μ ν + 3.17*gap ν μ - ∑' i, pairWeight μ ν i) :=
    (((gram (hm.interior hr) (hn.interior hr) hm hn).mul_left 0.83).add
      ((gram (hn.interior hr) (hm.interior hr) hn hm).mul_left 3.17)).sub
        (pair_summable hr hm hn h hu).hasSum
  rw [← sub_nonneg,← ht.tsum_eq,← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  change 0 ≤ ∑' i, f (Prod.swap i)
  rw [ht.summable.prod_symm.tsum_prod]
  apply tsum_nonneg
  intro t
  change 0 ≤ ∑' n, f (n,t)
  have hc := paired_moment hn h.pos 1 t
  suffices hh : 0 ≤ (∑' n, f (n,t)) / (mixed ν 1 t)^3 by
    simpa using (le_div_iff₀ (pow_pos hc 3)).mp hh
  apply mid_shape (mono_deficit hc) (secants hc) (mid_initial hn hb t) (nn_deficit hc)
  apply (((ht.summable.prod_symm.prod_factor t).hasSum).div_const ((mixed ν 1 t)^3)).congr_fun
  intro n
  change _ = f (n,t) / (mixed ν 1 t)^3
  unfold f drift pairWeight deficit gain coeff
  dsimp only
  rw [hu,mean hm,← mean hn]
  field_simp
  ring

end Response.SAT.Shape.Mid

namespace Response.SAT.SelectedReveal
open SATModel.Boundary (rate rate_pos in_box regular stationary chosen second_pos)
open Reflection (two_pole_price gap_order penalty)
local notation "P" => SATModel.Boundary.prior

theorem selected_mid_bound {ν : ChannelLaw} (hn : Calibrated P ν)
    (hv : ν = transform rate ν) (hb : 0.315 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74) :
    score rate ν ≤ -0.00012 * rate * gap (End.full P) ν := by
  have hp := Frame.verified_prices hn hk
  have hd := rate_pos.le
  have hm := End.full_cal P
  have hf := End.full_reveals P
  obtain ⟨hl,hh⟩ := gap_order regular hm hn (Frame.four_box in_box) hf
  have hx := mul_nonneg hd hl
  have hy := mul_le_mul_of_nonneg_left hh hd
  have h₁ := hp.pair.trans (mul_le_mul_of_nonneg_left
    (Shape.Mid.mid_pair_bound hm hn hf hb) (by positivity))
  have h₂ := two_pole_price.improved (q := 0.9036) (by norm_num) hd regular SATModel.Boundary.stationary hm hn
    (End.full_fixed regular SATModel.Boundary.stationary) hv (by linarith only [hp.start,hp.finish,hx,hy])
  unfold penalty at h₂
  have hz : score rate (End.full P) = 0 := End.full_zero chosen
  linarith only [h₁,h₂,hx,hy,hz]

theorem selected_mid_sign {ν : ChannelLaw} (hn : Calibrated P ν)
    (hv : ν = transform rate ν) (hb : 0.315 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74) :
    score rate ν ≤ 0 := by
  have hg := calibrated_gap_nonneg regular (End.full_cal P) hn second_pos
  exact (selected_mid_bound hn hv hb hk).trans
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) rate_pos.le) hg)

end Response.SAT.SelectedReveal
