module

public import Response.SAT.Hankel
public import Response.SAT.RealGram
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ σ τ : Law} {M N A B L U V : ChannelLaw} {d : ℝ}

def curvature (d : ℝ) (M U V a : ChannelLaw) :=
  2*d*(rate d M V a (merge a U)-rate d M V a (merge a M))

theorem cross_marks (hr : Regular ρ) (hs : safe σ) (ht : safe τ)
    (ha : Calibrated σ A) (hb : Calibrated τ B)
    (hm : calibrated ρ M) (hu : calibrated ρ U) (hv : calibrated ρ V) (d : ℝ) :
    marked (sign d) (sign d) (laws (stamp hr hs ha hm hu)) (laws (stamp hr ht hb hm hv)) =
      curvature d M U V (merge A B) := by
  rw [marked_eq]
  simp only [positive,varied,stamp,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    placements,curvature,rate]
  ring

theorem marked_sym {ι : Type} [Fintype ι] (μ ν : ι → Measure State) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (c : ι → ℝ) :
    marked c c μ ν = marked c c ν μ := by
  have hh (P Q : Measure State) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : energy P Q = energy Q P := by
    unfold energy
    rw [← integral_prod_swap (μ := P) (ν := Q)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => field_sym p.2 p.1)
  unfold marked
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    by rw [hh,mul_comm (c i)]

def blocks (d : ℝ) (M N : ChannelLaw) {ι : Type} (f : ι → ChannelLaw)
    (x : ℝ) (i j : ι) := curvature d M (f i) (f j) (batch d (along M N x))

theorem poisson_blocks {ι : Type} (hd : 0 ≤ d) (hr : Regular ρ)
    (hm : calibrated ρ M) (hn : calibrated ρ N) {f : ι → ChannelLaw}
    (hf : ∀ i, calibrated ρ (f i)) : Hankel (blocks d M N f) := by
  let g := fun t i => stamp hr (hr.safe_arm (d/2)) ((hm.line hn t).batch_law (d/2)) hm (hf i)
  have he (s : ℝ) (hs : s ∈ unit) (t : ℝ) (ht : t ∈ unit) (i j : ι) :
      blocks d M N f ((s+t)/2) i j =
      marked (sign d) (sign d) (laws (g s i)) (laws (g t j)) := by
    unfold blocks g
    rw [cross_marks,mid_batch hd M N hs ht]
  constructor
  · intro t ht i j
    have hh := he t ht t ht
    rw [add_self_div_two] at hh
    rw [hh i j,hh j i,marked_sym]
  intro β inst t i ht
  have h := marked_pos (fun b => laws (g (t b) (i b))) (fun _ => sign d)
    (fun b p => (chosen (g (t b) (i b) p.1) p.2).sound)
  simpa only [he _ (ht _) _ (ht _)] using! (show
    Disk.Positive (fun a b => marked (sign d) (sign d) (laws (g (t a) (i a))) (laws (g (t b) (i b)))) from h)

theorem blocks_cont {ι : Type} (hd : 0 ≤ d) (hr : Regular ρ)
    (hm : calibrated ρ M) (hn : calibrated ρ N) {f : ι → ChannelLaw}
    (hf : ∀ i, calibrated ρ (f i)) (i j : ι) :
    ContinuousOn (fun t => blocks d M N f t i j) unit := by
  have ha := flow hd hr hm hn
  have hold {σ τ : Law} {P Q : ℝ → ChannelLaw} (hP : Flow d M N σ P)
      (hQ : Flow d M N τ Q) : ContinuousOn (fun t => rate d M (f j) (P t) (Q t)) segment :=
    continuousOn_const.mul
      (((series_continuous hP (hQ.mark hr.avoid_safe (hf j))).sub
        (series_continuous hP (hQ.mark hr.avoid_safe hm))).add
        ((series_continuous hQ (hP.mark hr.avoid_safe (hf j))).sub
        (series_continuous hQ (hP.mark hr.avoid_safe hm))))
  exact continuousOn_const.mul ((hold ha (ha.mark hr.avoid_safe (hf i))).sub
    (hold ha (ha.mark hr.avoid_safe hm)))
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.poisson_blocks
