module

public import Response.SAT.Flow
public import Mathlib.Analysis.Calculus.SmoothSeries
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
open Observation

variable {ρ σ τ : Law} {M N : ChannelLaw} {d t : ℝ} {A B : ℝ → ChannelLaw}

def rate (d : ℝ) (M N a b : ChannelLaw) :=
  d*((seriesFee a (merge b N) - seriesFee a (merge b M)) +
    (seriesFee b (merge a N) - seriesFee b (merge a M)))

theorem series_deriv (ha : Flow d M N σ A) (hb : Flow d M N τ B)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => seriesFee (A x) (B x)) (rate d M N (A t) (B t)) t := by
  have he : HasSum (fun i => delta d M N (A t) (B t) i) (rate d M N (A t) (B t)) :=
    (((ha.total (merge (B t) N) t).sub (ha.total (merge (B t) M) t)).add
      ((hb.total (merge (A t) N) t).sub (hb.total (merge (A t) M) t))).mul_left d
  have hf := hasDerivAt_tsum_of_isPreconnected
    (g := fun i x => partialBill (A x) (B x) i) (g' := fun i x => delta d M N (A x) (B x) i)
    ((ha.valid.cover_sum.summable.add hb.valid.cover_sum.summable).mul_left ‖d‖)
    isOpen_Ioo isPreconnected_Ioo
    (fun i x hx => (change ha hb i (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun i x _ => delta_bound ha hb i x) ht (ha.total (B t) t).summable ht
  rw [← he.tsum_eq]
  exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (ha.total (B x) x).tsum_eq.symm)

theorem series_sym {a b : ChannelLaw} (ha : SafeArm a) (hb : SafeArm b) :
    seriesFee a b = seriesFee b a := by
  have he : partialBill a b = partialBill b a := by
    funext i; unfold partialBill; ring
  exact (series_total ha b).unique (he.symm ▸ series_total hb a)

def firstMark (d : ℝ) (M N a : ChannelLaw) :=
  2*d*(seriesFee a (merge a N) - seriesFee a (merge a M))

def secondMark (d : ℝ) (M N a : ChannelLaw) :=
  2*d*(rate d M N a (merge a N)-rate d M N a (merge a M))

theorem first_mark (ha : Flow d M N σ A) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => seriesFee (A x) (A x)) (firstMark d M N (A t)) t := by
  convert series_deriv ha ha ht using 1
  unfold firstMark rate
  ring

theorem second_mark (ha : Flow d M N σ A) (hr : Regular ρ) (hm : calibrated ρ M)
    (hn : calibrated ρ N) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => firstMark d M N (A x)) (secondMark d M N (A t)) t :=
  ((series_deriv ha (ha.mark hr.avoid_safe hn) ht).sub
    (series_deriv ha (ha.mark hr.avoid_safe hm) ht)).const_mul _
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.second_mark
