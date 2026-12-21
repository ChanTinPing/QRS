module

public import Response.ERLower.MarginalMix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Slot likelihood entropy splits into a divergence on observations and
the information on the latent record. This exact finite identity is used
twice, before and after throwing away the bare histories. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {D X I : Type} [Fintype D] [Fintype X] [Fintype I] [DecidableEq I]

def relativePrice (p q : Probe.Law X) : ℝ :=
  avg p (fun x => log (p.w x) - log (q.w x))

def latentInfo (u : Probe.Law D) (v : D → Probe.Law X) : ℝ :=
  avg u (fun d => relativePrice (v d) (mixedLaw u v))

theorem relative_mixture_split (u : Probe.Law D) (v : D → Probe.Law X) (q : Probe.Law X) :
    avg u (fun d => relativePrice (v d) q) =
      relativePrice (mixedLaw u v) q + latentInfo u v := by
  unfold latentInfo relativePrice
  simp_rw [avg_sub]
  rw [avg_mixed u v (fun x => log ((mixedLaw u v).w x)),
    avg_mixed u v (fun x => log (q.w x))]
  ring

theorem avg_tensor_at (m : I → Probe.Law X) (f : X → ℝ) (i : I) :
    avg (tensor m) (fun x => f (x i)) = avg (m i) f := by
  rw [tensor_refresh m i]
  simp only [Function.update_self,avg_const]

theorem tensor_relative_price (m n : I → Probe.Law X) (hn : ∀ i x,0<(n i).w x) :
    relativePrice (tensor m) (tensor n) = ∑ i,relativePrice (m i) (n i) := by
  unfold relativePrice
  have H : avg (tensor m) (fun x => log (∏ i,(m i).w (x i))-log (∏ i,(n i).w (x i))) =
      avg (tensor m) (fun x => ∑ i,(log ((m i).w (x i))-log ((n i).w (x i)))) := by
    unfold avg
    apply sum_congr rfl
    intro x _
    by_cases h : ∃ i,(m i).w (x i)=0
    · obtain ⟨i,hi⟩ := h
      have hp : (tensor m).w x=0 := prod_eq_zero (mem_univ i) hi
      rw [hp,zero_mul,zero_mul]
    · have h' (i : I) : (m i).w (x i)≠0 := fun hi => h ⟨i,hi⟩
      change (tensor m).w x * (log (∏ i,(m i).w (x i))-log (∏ i,(n i).w (x i))) = _
      rw [Real.log_prod (fun i _ => h' i),Real.log_prod (fun i _ => (hn i (x i)).ne')]
      simp only [sum_sub_distrib]
  change avg (tensor m) (fun x => log (∏ i,(m i).w (x i))-log (∏ i,(n i).w (x i))) = _
  rw [H,avg_finite_sum]
  apply sum_congr rfl
  intro i _
  exact avg_tensor_at m (fun x => log ((m i).w x)-log ((n i).w x)) i

theorem star_observation_price (u : Probe.Law D) (v : D → I → Probe.Law X)
    (q : I → Probe.Law X) (hq : ∀ i x,0<(q i).w x) :
    relativePrice (mixedLaw u (fun d => tensor (v d))) (tensor q) =
      (∑ i,avg u (fun d => relativePrice (v d i) (q i))) -
        latentInfo u (fun d => tensor (v d)) := by
  have H := relative_mixture_split u (fun d => tensor (v d)) (tensor q)
  simp_rw [tensor_relative_price _ q hq,avg_finite_sum] at H
  linarith only [H]

end Response.ERLower

#print axioms Response.ERLower.star_observation_price
