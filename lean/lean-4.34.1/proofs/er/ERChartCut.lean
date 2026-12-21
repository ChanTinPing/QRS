module

public import ERScalarStar
public import ERScalarEdge
public import ERChartCompact
@[expose] public section

/-! Reindex the size-biased excess law at the actual cutoff. The
degree-zero term of the compact potential is exactly zero. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Filter Finset Response.ER QRSColour Macro
open scoped Classical Topology

variable {k l : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

def clipped (l : ℕ) (μ : ProbabilityMeasure (T k)) :=
  Probe.avg (tag hd l) (fun j => (2/((j.val:ℝ)+1)) * star hk (j.val+1) μ) -
    compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ

def partialStar (d : ℝ) (l : ℕ) (μ : ProbabilityMeasure (T k)) :=
  ∑' j : ℕ, if j ≤ l+1 then poissonMass d j * star hk j μ else 0

theorem star_zero (μ : ProbabilityMeasure (T k)) : star hk 0 μ = 0 := by
  simp [star,compactStarRead,entropyMass,ER.Channel.Z,ER.Channel.E]

theorem clip_scale (l : ℕ) (μ : ProbabilityMeasure (T k)) :
    d * clipped hd hk l μ = 2 * (partialStar hk d l μ / normalizer d l) -
      d * compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ := by
  rw [clipped,mul_sub]
  congr 1
  unfold partialStar
  rw [tsum_eq_sum (s:=range (l+1+1)) (fun j hj => by
    have hn : ¬ j ≤ l+1 := by simpa [Nat.lt_succ_iff] using hj
    simp [hn]),← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Fin.val_zero,star_zero,mul_zero,ite_self,zero_add,Fin.val_succ]
  rw [Probe.avg,mul_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ite_eq_left (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))]
  simp only [tag]
  have h := poisson_shift d i.val
  rw [show poissonMass d (i.val+1) = d*poissonMass d i.val / ((i.val:ℝ)+1) from
    (eq_div_iff (by positivity)).mpr h]
  ring

#print axioms clip_scale
end Response.ERLower.Chart
