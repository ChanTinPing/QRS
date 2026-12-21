module

public import CriticalQueryActualLateNativeCyclicPacketBounds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section

theorem native_conditioned_mean_nonneg_upper {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (A : Ω→Prop) (hA : 0<eventProb P A) (f : Ω→ℝ) (hf : ∀ω,0≤f ω) :
    pathMean (nativeConditionalFiniteLaw P A hA) f≤pathMean P f/eventProb P A := by
  apply (le_div_iff₀ hA).mpr
  rw [mul_comm,native_conditional_mean_scaled]
  unfold pathMean
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
  change (if A ω then f ω else 0)≤f ω
  split
  · exact le_rfl
  · exact hf ω

theorem native_cyclic_good_packet_root_rate
    {V : Type*} [Fintype V] [DecidableEq V] (a : Finset V→ℝ) (ha : ∀C,0≤a C)
    (A : ForestCorePacket V→Prop)
    (hA : 0<eventProb (piLaw (fun C=>window (a C) (ha C) 2)) A)
    (hMass : 1/2≤eventProb (piLaw (fun C=>window (a C) (ha C) 2)) A)
    (x : V) :
    pathMean (nativeConditionalFiniteLaw (piLaw (fun C=>window (a C) (ha C) 2)) A hA)
      (fun w=>if x∈nativePacketSeed w then (1:ℝ) else 0)≤
      2*(∑ C∈univ.filter (fun C=>x∈C),a C) := by
  let P := piLaw (fun C=>window (a C) (ha C) 2)
  let f := fun w=>if x∈nativePacketSeed w then (1:ℝ) else 0
  refine (native_conditioned_mean_nonneg_upper P A hA f (fun ω=>by dsimp [f]; split <;> positivity)).trans ?_
  have hB := forest_packet_seed_mean (id : Finset V→Finset V) a ha x
  have hB' : pathMean P f≤∑ C∈univ.filter (fun C=>x∈C),a C := hB
  refine (div_le_div_of_nonneg_right hB' hA.le).trans ?_
  have h0 : 0≤∑ C∈univ.filter (fun C=>x∈C),a C := sum_nonneg (fun i _=>ha i)
  exact (div_le_div_of_nonneg_left h0 (by norm_num) hMass).trans_eq (by ring)

theorem native_planted_quota_rate_not_increased (V r K : ℝ)
    (hK : 0≤K) (hV : K<V) (hr : r≤V) :
    (r-K)/(V-K)≤r/V := by
  have hN : 0<V := hK.trans_lt hV
  apply (div_le_div_iff₀ (sub_pos.mpr hV) hN).mpr
  nlinarith only [mul_nonneg hK (sub_nonneg.mpr hr)]

#print axioms native_cyclic_good_packet_root_rate
end
end JSP960.CriticalQuery.FixedSample

