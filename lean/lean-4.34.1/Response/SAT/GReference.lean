module

public import Response.SAT.GSurplus
public import Response.SAT.GTurn
public import Response.SAT.GTailCap
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
open SATModel.Field (Rates Box arm_warning)
open SATModel.Field.Mesh (verified_accurate uniform_arm surrogate_alive surrogate)
open SATModel.Boundary (rate_mem in_box)
open Response.SAT.Frame (exactCap capNum capDen)
variable {P : Law} {d : ℝ} {ν : ChannelLaw}

theorem early_checked : ∀ i : Fin 13, capNum i.val * 10^10 =
    caps.getD i.val 0 * capDen i.val := by
  decide +kernel

theorem early_cap {i : ℕ} (hi : i < 13) : exactCap i = cap i := by
  have he : capNum i * 10^10 = caps.getD i 0 * capDen i := early_checked ⟨i,hi⟩
  obtain ⟨_,_,_,hd⟩ := Frame.cap_positions ⟨i,by omega⟩
  rw [exactCap,cap,div_eq_div_iff (Nat.cast_pos.mpr hd).ne' (by norm_num)]
  exact_mod_cast he

def Thirteen : Prop := ∀ i : ℕ, i < 13 →
    12.80036 * cap i * (image surrogate i + 0.0000071*3.9*((i:ℝ)+1)) ≤ 0.9036 * low i

theorem tested_from_thirteen (hd : d ∈ Rates) (hp : P ∈ Box) (h : Thirteen) :
    Green.Tested d P := by
  obtain ⟨hl,_,hu⟩ := uniform_arm verified_accurate hd hp
  rw [arm_warning] at hl hu
  have hd₀ : 0 ≤ d := (by norm_num [SATModel.Field.lo,SATModel.Field.lower] :
    0 ≤ SATModel.Field.lo).trans hd.1
  have hd₁ : 2*d ≤ 12.80036 := by
    have hm := hd.2
    norm_num [SATModel.Field.hi,SATModel.Field.upper] at hm
    linarith
  intro i
  let j := min i 12
  have hj : j < 13 := by unfold j;omega
  have hm : Green.coeffs P i ≤ cap j := by
    rw [←early_cap hj]
    exact (moment_anti P (show j+1 ≤ i+1 by unfold j;omega)).trans
      (Frame.cap_sound hp j (by omega))
  have hn : 0 ≤ Green.coeffs P i := moment_nn P (i+1)
  have hi : 0 ≤ image (armPrior d P) i :=
    le_trans (by simp : (0:ℝ) ≤ ∑ n ∈ (∅ : Finset ℕ), L (armPrior d P) n i *
      act (armPrior d P) weight n) (mixed_column hl.1 i ∅)
  have he : image (armPrior d P) i ≤ image surrogate j + 0.0000071*3.9*((j:ℝ)+1) := by
    refine (image_anti hl.1 (min_le_left i 12)).trans
      ((image_near hl surrogate_alive j).trans (add_le_add le_rfl ?_))
    apply (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 3*j+2 by positivity)).trans
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  exact (mul_le_mul (mul_le_mul hd₁ hm hn (by norm_num)) he hi
    (mul_nonneg (by norm_num) (hn.trans hm))).trans <|
    (h j hj).trans (mul_le_mul_of_nonneg_left (floor i) (by norm_num))

theorem selected :
    Green.Tested SATModel.Boundary.rate SATModel.Boundary.prior :=
  tested_from_thirteen rate_mem in_box surplus

open SATModel.Boundary (rate_pos regular)

/-- Both reference comparisons at the selected root, with no numerical
or approximation hypotheses left. -/
theorem reference_pair (hn : Calibrated SATModel.Boundary.prior ν) :
    Reflection.costPair SATModel.Boundary.rate (End.full SATModel.Boundary.prior) ν ≤
      SATModel.Boundary.rate*0.9036*∑' i, Shape.pairWeight (End.full SATModel.Boundary.prior) ν i :=
  Green.full_pair rate_pos.le regular (Frame.four_box in_box) selected hn

theorem reference_single (hn : Calibrated SATModel.Boundary.prior ν) :
    Reflection.costSingle SATModel.Boundary.rate (End.full SATModel.Boundary.prior) ν
      (End.full SATModel.Boundary.prior) ≤ SATModel.Boundary.rate*0.9036*
        SAT.gap (End.full SATModel.Boundary.prior) ν :=
  Green.full_single rate_pos.le regular (Frame.four_box in_box) selected hn

theorem priced_selected (hg : Frame.MovingGrid SATModel.Boundary.rate SATModel.Boundary.prior)
    (hn : Calibrated SATModel.Boundary.prior ν) (hk : Frame.kappa SATModel.Boundary.rate ν ≤ 0.74) :
    Reflection.Prices SATModel.Boundary.rate (End.full SATModel.Boundary.prior) ν :=
  Frame.priced_chosen selected hg hn hk

end Response.SAT.Disk.Geo
#print axioms Response.SAT.Disk.Geo.early_checked
#print axioms Response.SAT.Disk.Geo.tested_from_thirteen
#print axioms Response.SAT.Disk.Geo.selected
#print axioms Response.SAT.Disk.Geo.reference_pair
#print axioms Response.SAT.Disk.Geo.reference_single
#print axioms Response.SAT.Disk.Geo.priced_selected
