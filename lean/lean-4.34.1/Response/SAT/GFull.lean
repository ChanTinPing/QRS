module

public import Response.SAT.GEstimate
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation Disk.Geo Shape
variable {ρ : ER.Law} {d : ℝ} {ν : ChannelLaw}

def coeffs (ρ : ER.Law) (i : ℕ) := Shape.prior ρ (i+1)

def Tested (d : ℝ) (ρ : ER.Law) :=
  Bound (armPrior d ρ) d (coeffs ρ)

theorem tested_of_proxy {Q R : ER.Law}
    (hd : 0 ≤ d) (hd' : d ≤ 6.40018) (hp : Regular ρ) (hq : Regular Q)
    (hρ : Disk.Live R) (hr : Table R)
    (h : Disk.Close (Disk.hits (Disk.retain ρ)) (Disk.hits (Disk.retain Q)) 0.00000099)
    (hs : Disk.Close (Disk.hits (armPrior d Q)) (Disk.hits R) 0.000000083)
    (hc : ∀ i < 13, Disk.moment ρ (i+1) ≤ cap i) : Tested d ρ := by
  intro i
  have hh := rows hd hd' hp hq hρ hr h hs hc i
  have hi : 0 ≤ Disk.Geo.image (armPrior d ρ) i :=
    le_trans (by simp : (0:ℝ) ≤ ∑ n ∈ (∅ : Finset ℕ), L (armPrior d ρ) n i *
      act (armPrior d ρ) Disk.Geo.weight n) (mixed_column (hp.safe_arm d).1 i ∅)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left (Disk.moment ρ (i+1)) (Disk.moment ρ 13))
      (by positivity : 0 ≤ 2*d)) hi).trans hh

theorem coeffs_pos (h : Four ρ) (i : ℕ) : 0 < coeffs ρ i := by
  unfold coeffs
  rw [← Shape.mean (End.full_cal ρ)]
  exact paired_moment (End.full_cal ρ) h.pos _ _

theorem full_pair (hd : 0 ≤ d) (hr : Regular ρ) (h : Four ρ)
    (ht : Tested d ρ) (hn : Calibrated ρ ν) :
    costPair d (End.full ρ) ν ≤ d*0.9036*∑' i, pairWeight (End.full ρ) ν i := by
  have hm := End.full_cal ρ
  refine estimate hd (hm.arm d) (hm.push hm avoid_cont avoid_affine)
    (hn.push hn avoid_cont avoid_affine) (hr.safe_arm d) hr.avoid_safe (full_warning ρ)
    (End.binary.arm (End.full_bit ρ) d) (coeffs_pos h) ht ?_
  apply (pair_summable hr hm hn h (End.full_reveals ρ)).hasSum.congr_fun
  intro i
  unfold budget pairWeight coeffs
  dsimp only
  rw [vector_hit,End.full_reveals ρ,Shape.mean hm,Shape.mean hn]
  ring

theorem full_single (hd : 0 ≤ d) (hr : Regular ρ) (h : Four ρ)
    (ht : Tested d ρ) (hn : Calibrated ρ ν) :
    costSingle d (End.full ρ) ν (End.full ρ) ≤ d*0.9036*SAT.gap (End.full ρ) ν := by
  have hm := End.full_cal ρ
  refine estimate hd (hm.arm d) (hm.push hm avoid_cont avoid_affine)
    (hm.push hn avoid_cont avoid_affine) (hr.safe_arm d) hr.avoid_safe (full_warning ρ)
    (End.binary.arm (End.full_bit ρ) d) (coeffs_pos h) ht ?_
  apply (gram (hm.interior hr) (hn.interior hr) hm hn).congr_fun
  intro i
  have hp := coeffs_pos h i.2
  unfold coeffs at hp
  unfold budget drift coeffs coeff
  rw [vector_hit,End.full_reveals ρ,Shape.mean hm,Shape.mean hn]
  field_simp
  ring

theorem prices (hd : 0 ≤ d) (hr : Regular ρ) (h : Four ρ)
    (ht : Tested d ρ) (hn : Calibrated ρ ν)
    (hf : costSingle d (End.full ρ) ν ν ≤ d*1.954*SAT.gap (End.full ρ) ν) :
    Prices d (End.full ρ) ν :=
  ⟨full_pair hd hr h ht hn,full_single hd hr h ht hn,hf⟩
end Response.SAT.Green
#print axioms Response.SAT.Green.tested_of_proxy
#print axioms Response.SAT.Green.prices
