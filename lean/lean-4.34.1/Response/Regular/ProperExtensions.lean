module

public import Response.ER.ExtensionPairs
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {V D I C : Type} [Fintype V] [Fintype D] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq D] [DecidableEq I] [DecidableEq C]

theorem proper_extensions (g : V → D) (v : I × Bool → V) (s : Finset (V → C × C))
    (q : D → Probe.Law (C × C)) (p : Probe.Law (C × C))
    (hs : ∀ a ∈ s, Joint g a q)
    (hp : ∀ a ∈ s, Typical (I × Bool) p (histogram (a ∘ v)))
    (pos : ∀ a, 0 < legalMass p a) :
    pairCount v s 0 ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card (C × C) *
        exp (lines g q + Fintype.card I * Probe.avg p (fun a => log (legalMass p a))) := by
  have w : Tendsto (fun t => Probe.avg p (toll p t)) atTop
      (𝓝 (Probe.avg p (fun a => log (legalMass p a)))) := by
    unfold Probe.avg
    refine tendsto_finsetSum _ fun a _ => ?_
    have h := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add
      (legalMass p a))
    rw [add_zero] at h
    exact (h.log (pos a).ne').const_mul _
  have e := (((w.const_mul (Fintype.card I:ℝ)).const_add (lines g q)).rexp).const_mul
    (((Fintype.card (I × Bool):ℝ)+1)^Fintype.card (C × C))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds e ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [mul_zero,add_zero] using extensions g v s q p hs hp 0 ht

end Response.Regular
