module

public import CriticalQueryTrueResidualPaddedMoment
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

theorem second_moment_of_exponential_excess (P : FiniteLaw A) (Y : A→ℝ) (θ a : ℝ)
    (hθ : 0<θ) (hY : ∀ x,0≤Y x)
    (hE : pathMean P (fun x=>Real.exp (θ*Y x))≤1+a) :
    pathMean P (fun x=>(Y x)^2)≤2*a/θ^2 := by
  have hm : pathMean P (fun x=>1+(θ^2/2)*(Y x)^2)≤
      pathMean P (fun x=>Real.exp (θ*Y x)) := by
    unfold pathMean
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
    have H := Real.quadratic_le_exp_of_nonneg (mul_nonneg hθ.le (hY x))
    have hN := mul_nonneg hθ.le (hY x)
    nlinarith only [H,hN]
  have hId : pathMean P (fun x=>1+(θ^2/2)*(Y x)^2)=
      1+(θ^2/2)*pathMean P (fun x=>(Y x)^2) := by
    unfold pathMean
    simp only [mul_add,mul_one,sum_add_distrib,P.total]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [hId] at hm
  have H := hm.trans hE
  apply (le_div_iff₀ (by positivity : 0<θ^2)).mpr
  linarith only [show pathMean P (fun x=>(Y x)^2)*θ^2 =
    2*((θ^2/2)*pathMean P (fun x=>(Y x)^2)) by ring,H]

end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Rooted second moment on the truncated genuine component tape.
A comparison of only the exponential tail would lose one factor δ;
the bounded O(δ) exponential excess after padding avoids that loss. -/
theorem true_component_single_root_second_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (v : V) (hQ : active T₀.state.queue=[v])
    (p δ : ℝ) (hp : 0≤p) (hδ : 0<δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hRoom : n*Δ<T₀.state.unseen.card)
    (hRate : (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)≤p) :
    pathMean (pathLaw (trueComponentKernel G T₀) [] n)
      (fun w=>(aliveCount (fun o : Arrival (V:=V)=>o≠none) n w:ℝ)^2)≤16384/δ^3 := by
  have hE := true_component_exact_slice_exp_moment G T₀ p δ hp hδ.le φ hφ hRow n Δ hOne hΔ hRoom hRate
  have hP : siteQueuePotential φ δ T₀≤1+δ/8 := by
    simp only [siteQueuePotential,hQ,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    linarith only [mul_le_mul_of_nonneg_left (hφ v).2 hδ.le]
  let P := pathLaw (trueComponentKernel G T₀) [] n
  let Y := fun w : Path (Arrival (V:=V)) n=>(aliveCount (fun o : Arrival (V:=V)=>o≠none) n w:ℝ)
  have H := second_moment_of_exponential_excess P Y (δ^2/256) (δ/8) (by positivity)
    (fun x=>by positivity) (hE.trans hP)
  apply H.trans_eq
  field_simp [hδ.ne']
  ring

end
end JSP960.CriticalQuery.FixedSample
