module

public import CriticalQueryActualLateNativeCyclicCanvasPacket
public import CriticalQueryTrueResidualForestNativeCorePoissonBad
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem forest_packet_seed_size_mean
    (F : I→Finset V) (a : I→ℝ) (ha : ∀i,0≤a i) :
    pathMean (piLaw (fun i=>window (a i) (ha i) 2))
      (fun w=>(forestPacketSeed F w).card) ≤ ∑ i,(F i).card*a i := by
  let P := piLaw (fun i=>window (a i) (ha i) 2)
  let s := forestPacketSeed F
  have hMean : pathMean P (fun w=>(s w).card)=
      ∑ x,pathMean P (fun w=>if x∈s w then (1:ℝ) else 0) := by
    unfold pathMean
    have hW (w : I→Option (Fin 2)) :
        ((s w).card:ℝ)=∑ x : V,if x∈s w then (1:ℝ) else 0 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [hW,mul_sum]
    rw [sum_comm]
  rw [hMean]
  refine (sum_le_sum (s:=(univ : Finset V))
    (fun x _=>forest_packet_seed_mean F a ha x)).trans_eq ?_
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = (∑ x : V,if x∈F i then (1:ℝ) else 0)*a i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : x∈F i <;> simp [h]
    _ = _ := by rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem forest_packet_seed_size_tail
    (F : I→Finset V) (a : I→ℝ) (ha : ∀i,0≤a i) (L : ℝ) (hL : 0<L) :
    eventProb (piLaw (fun i=>window (a i) (ha i) 2))
      (fun w=>L<(forestPacketSeed F w).card)≤ (∑ i,(F i).card*a i)/L := by
  let P := piLaw (fun i=>window (a i) (ha i) 2)
  have hB := forest_packet_seed_size_mean F a ha
  apply (le_div_iff₀ hL).mpr
  refine le_trans ?_ hB
  unfold eventProb pathMean
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  by_cases hw : L<(forestPacketSeed F w).card
  · simp only [ite_eq_left hw]
    exact mul_le_mul_of_nonneg_left hw.le (P.nonneg w)
  · simp only [ite_eq_right hw,zero_mul]
    exact mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)

theorem forest_packet_overflow_tail (a : I→ℝ) (ha : ∀i,0≤a i) :
    eventProb (piLaw (fun i=>window (a i) (ha i) 2)) (fun w=>∃i,w i=none)≤
      ∑ i,(a i)^2 := by
  let P := piLaw (fun i=>window (a i) (ha i) 2)
  have h := eventProb_union_le P (univ : Finset I) (fun i w=>w i=none)
  simp only [mem_univ,true_and] at h
  refine h.trans (sum_le_sum (fun i _=>?_))
  change eventProb (piLaw (fun i=>window (a i) (ha i) 2)) (fun w=>(·=none) (w i))≤_
  rw [forest_packet_coordinate_event (fun j=>window (a j) (ha j) 2) i (fun z=>z=none),
    native_eventProb_atom_mass]
  exact forest_packet_poisson_duplicate (a i) (ha i)

theorem native_cyclic_packet_outside_catalogue_zero
    (G : SimpleGraph V) (K : Finset ℕ) (r : ℕ) :
    let a := forestCoreNativeActivity G K r
    eventProb (piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2))
      (fun w=>∃ C∉forestCoreCatalogLengths G K,w C≠some 0)=0 := by
  classical
  intro a
  let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
  let U := (univ : Finset (Finset V))\forestCoreCatalogLengths G K
  have h := eventProb_union_le P U (fun C w=>w C≠some 0)
  have hE : (fun w : ForestCorePacket V=>∃C∈U,w C≠some 0)=
      (fun w=>∃C∉forestCoreCatalogLengths G K,w C≠some 0) := by
    funext w
    simp only [U,mem_sdiff,mem_univ,true_and]
  rw [hE] at h
  have hZ : ∑ i∈U,eventProb P (fun w=>w i≠some 0)=0 := by
    apply sum_eq_zero
    intro i hi
    change eventProb (piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2))
      (fun w=>(·≠some 0) (w i))=0
    rw [forest_packet_coordinate_event (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
      i (fun z=>z≠some 0)]
    apply le_antisymm _ (eventProb_nonneg _ _)
    refine (forest_packet_poisson_activity (a i) (forest_core_native_activity_nonneg G K r i)).trans_eq ?_
    unfold a forestCoreNativeActivity U at *
    rw [ite_eq_right (mem_sdiff.mp hi).2]
  rw [hZ] at h
  exact le_antisymm h (eventProb_nonneg _ _)

#print axioms forest_packet_seed_size_tail
#print axioms forest_packet_overflow_tail
#print axioms native_cyclic_packet_outside_catalogue_zero
end
end JSP960.CriticalQuery.FixedSample

