module

public import CriticalQueryTrueResidualForestNativeJansonActual
public import CriticalQueryTrueResidualForestNativeHolePerron
public import CriticalQueryTrueResidualForestNativeEarWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_adj_kernel_pow_two_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 2 x=
      residualRawTwoWalks G x y := by
  have h := forest_perron_two_step_codegree G 1 (fun _=>1) (by norm_num)
    (fun _=>by norm_num) x y
  have he : forestPerronTransition (forestAdjMatrix G) 1 (fun _=>1)=forestAdjMatrix G := by
    funext a b
    unfold forestPerronTransition
    simp
  rw [he,mul_one,one_pow,one_mul,div_one] at h
  exact h

theorem forest_true_hole_core_poisson_absence (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (Q : Finset (Finset H)) (M : ℕ)
    (q lam B C : ℝ) (φ : H→ℝ) (hq : 0<q) (hq1 : q<1) (hLam : 0<lam)
    (hB : 0≤B) (hC : 0≤C) (hν : q*lam<1) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x : H,(∑ y : H,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hG : ∀ F∈Q,forestChordlessCycleSupport (G.comap Subtype.val) F)
    (hM : ∀ F∈Q,F.card≤M)
    (hCo : ∀ x y : V,x≠y→ residualRawTwoWalks G x y≤B)
    (h3 : ∀ x y,forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 3 x≤C)
    (hSmall : ∀ F∈Q,2*(F.card:ℝ)^2*(q*B+(16*C/(q*lam^3))/(1-q*lam))<1) :
    let p := fun F : Finset H=>q^F.card
    let W := fun F : Finset H=>2*(F.card:ℝ)^2*(q*B+(16*C/(q*lam^3))/(1-q*lam))
    let μ := ∑ F∈Q,p F
    let V0 := ∑ F∈Q,(p F)^2/(1-p F)
    let J := ∑ F∈Q,(p F/(1-p F))*(W F/(1-W F))
    let P := bitField q hq.le hq1.le
    Real.exp (-μ-V0)≤eventProb P (avoids (fun F=>allPresent F) Q) ∧
      eventProb P (avoids (fun F=>allPresent F) Q)≤Real.exp (-μ+J) := by
  have hA (x y : V) : 0≤forestAdjMatrix G x y := by unfold forestAdjMatrix; split <;> positivity
  have hG' : forestAdjMatrix (G.comap (Subtype.val : H→V))=(fun x y : H=>forestAdjMatrix G x y) := by
    funext x y
    unfold forestAdjMatrix
    by_cases h : G.Adj x.val y.val <;> simp [h]
  refine forest_true_core_relative_poisson_absence (G.comap Subtype.val) Q M q B (16*C/(q*lam^3))
    (q*lam) hq.le hq1 hB (by positivity) (by positivity) hν hG hM ?_ ?_ hSmall
  · intro x y he
    rw [hG']
    exact (forest_atomic_power_restrict_mono H univ (subset_univ _) _ hA y 2 x).trans (by
      rw [forest_adj_kernel_pow_two_eq]
      exact hCo x y (fun H=>he (Subtype.ext H)))
  · intro x y j hj
    rw [hG']
    exact forest_hole_perron_long_ear_prob H _ hA lam hLam φ hφ hev C q hC hq h3
      (j+1) (by omega) x y

#print axioms forest_true_hole_core_poisson_absence
end
end JSP960.CriticalQuery.FixedSample
