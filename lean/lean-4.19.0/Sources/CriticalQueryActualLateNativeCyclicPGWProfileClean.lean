module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalProfile
public import CriticalQueryActualLateNativeCyclicPGWCleanPacketLaw
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_cyclic_good_packet_push {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (good : X→Prop) [DecidablePred good] (h : 0<eventProb P good)
    (f : X→Y) :
    mapLaw (nativeCyclicLawOnGood P good h) (fun w=>f w.val)=
      mapLaw (nativeConditionalFiniteLaw P good h) f := by
  apply eqLaw_of_mass
  funext y
  rw [forest_planted_map_mass_event,forest_planted_map_mass_event]
  have hm := native_cyclic_law_on_good_mean P good h (fun w=>@ite ℝ (f w=y) (Classical.propDecidable _) 1 0)
  unfold eventProb pathMean at *
  simp only [mul_ite,mul_one,mul_zero] at hm
  refine Eq.trans ?_ (hm.trans ?_)
  · apply sum_congr rfl
    intro z _
    by_cases hz : f z.val=y <;> simp [hz]
  · apply sum_congr rfl
    intro z _
    by_cases hz : f z=y <;> simp [hz]

theorem native_cyclic_good_packet_push_tv {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (good : X→Prop) [DecidablePred good] (h : 0<eventProb P good)
    (f : X→Y) :
    EventTVBound (mapLaw P f).mass (mapLaw (nativeCyclicLawOnGood P good h) (fun w=>f w.val)).mass
      (eventProb P (fun w=>¬good w)) := by
  rw [native_cyclic_good_packet_push P good h f]
  have hh := eventTV_of_halfMassL1 P (nativeConditionalFiniteLaw P good h)
  rw [native_conditioning_half_l1_exact] at hh
  exact eventTVBound_pushMass hh f

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4500000 in
/-- Exact finite count comparison on the same conditional clean packet
used in the planted offspring coupling. The sole global errors here are
the probability of a bad seed packet and the Poisson rate discrepancy. -/
theorem native_cyclic_clean_physical_profile_close
    (G : SimpleGraph V) (r L : ℕ) (hr : 2≤r) (μ : ℝ) (hμ : 0≤μ) (hμU : μ≤1)
    (e : ℝ) (_he : 0≤e) (hq1 : (r:ℝ)/Fintype.card V≤1)
    (good : ForestCorePacket V→Prop) [DecidablePred good] :
    let q := (r:ℝ)/Fintype.card V
    let K := nativePGWCatalog L
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    let b := fun l : Fin L=>q^(l.val+4)*(forestCoreCatalogLength G (l.val+4)).card
    (∑ l,|b l-nativeCyclicLengthIntensity μ l|)≤e →
    ∀ hp : 0<eventProb P good,
    EventTVBound (mapLaw (nativeCyclicLawOnGood P good hp) (fun w=>nativePhysicalCyclicProfile r L w.val)).mass
      (nativeCyclicCanonicalCountLaw r L μ hμ).mass
      (eventProb P (fun w=>¬good w)+q^3*(L+e)+√e) := by
  intro q K a P b hE hp
  have hTotal : (∑ C,a C)=∑ l,b l := by
    rw [forest_core_native_activity_sum,forest_core_catalog_lengths_weight]
    unfold K nativePGWCatalog
    rw [sum_image (fun _ _ _ _ h=>Nat.add_right_cancel h)]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  have hBase : (∑ l : Fin L,nativeCyclicLengthIntensity μ l)≤L := by
    have h (l : Fin L) : nativeCyclicLengthIntensity μ l≤1 := by
      unfold nativeCyclicLengthIntensity
      have hs : 0<(2:ℝ)*(l.val+4:ℕ) := by positivity
      apply (div_le_iff₀ hs).mpr
      have hq : μ^(l.val+4)≤1 := pow_le_one₀ hμ hμU
      have hK : (4:ℝ)≤((l.val+4:ℕ):ℝ) := by exact_mod_cast (show 4≤l.val+4 by omega)
      nlinarith only [hq,hK]
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] using
      sum_le_sum (s:=(univ : Finset (Fin L))) (fun l _=>h l)
  have hB : (∑ l,b l)≤(L:ℝ)+e := by
    have h' : (∑ l,(b l-nativeCyclicLengthIntensity μ l))≤e :=
      (sum_le_sum (fun l _=>le_abs_self (b l-nativeCyclicLengthIntensity μ l))).trans hE
    rw [sum_sub_distrib] at h'
    linarith only [h',hBase]
  have hK (l : ℕ) (hl : l∈K) : 3≤l := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    omega
  have hDup := (native_cyclic_catalogue_square_sum G K r hK hq1).trans
    (mul_le_mul_of_nonneg_left (hTotal.trans_le hB) (show 0≤q^3 by positivity))
  have hQ := native_cyclic_physical_profile_close G r L hr μ hμ
  dsimp only at hQ
  have hCond := native_cyclic_good_packet_push_tv P good hp (nativePhysicalCyclicProfile r L)
  intro E
  exact (eventTVBound_triangle (fun X=>by simpa only [abs_sub_comm] using hCond X) hQ E).trans
    (by have hS := Real.sqrt_le_sqrt hE; linarith only [hS,hDup])

#print axioms native_cyclic_clean_physical_profile_close
end
end JSP960.CriticalQuery.FixedSample
