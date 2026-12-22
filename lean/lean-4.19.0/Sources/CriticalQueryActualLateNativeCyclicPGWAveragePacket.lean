module

public import CriticalQueryActualLateNativeCyclicPGWPacketConditional
public import CriticalQueryActualLateNativeCyclicPGWPhysical
public import CriticalQueryReferenceKernelAssembly
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

private theorem native_packet_kernel_avg_tv {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (Q R : X→FiniteLaw Y) (c : X→ℝ)
    (h : ∀ x,EventTVBound (Q x).mass (R x).mass (c x)) :
    EventTVBound (applyFiniteRandomKernel P Q).mass (applyFiniteRandomKernel P R).mass (pathMean P c) := by
  have h0 : EventTVBound P.mass P.mass 0 := fun S=>by simp
  have H := reference_joint_kernel_tv P P Q R 0 c h0 h
  have H1 := eventTVBound_pushMass H (Prod.snd : X×Y→Y)
  simpa only [applyFiniteRandomKernel,referenceJointMass,join,zero_add,mean,pathMean] using! H1

private theorem native_packet_kernel_apply_tv {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P Q : FiniteLaw X) (K : X→FiniteLaw Y) (ε : ℝ)
    (h : EventTVBound P.mass Q.mass ε) :
    EventTVBound (applyFiniteRandomKernel P K).mass (applyFiniteRandomKernel Q K).mass ε := by
  intro B
  exact (eventTV_of_halfMassL1 _ _ B).trans ((mass_l1_common_random_kernel_contracts P Q K).trans
    (halfMassL1_le_of_EventTV _ _ _ h))

set_option maxHeartbeats 6800000 in
theorem native_clean_physical_pgw_packets_to_canonical
    {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : FiniteLaw Ω) (ω : Ω→ForestCorePacket V)
    (r L W H : ℕ) (hr : 0<r) (hH : 0<H) (hR : 2*H≤r) (hW : r≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hSub : (r:ℝ)*q<1)
    (d : V) (σ ε M : ℝ) (hM : pathMean P (fun x=>(nativePacketSeed (ω x)).card)≤M)
    (hClean : ∀ x,NativeCyclicCleanPacket G (nativePGWCatalog L) σ (ω x))
    (hSmall : ∀ x,(nativePacketSeed (ω x)).card<r ∧ (nativePacketSeed (ω x)).card≤H) :
    let μ := (r:ℝ)*q
    let hμ : 0≤μ := by positivity
    let u := fun x=>nativePhysicalCyclicProfile r L (ω x)
    EventTVBound (mapLaw P u).mass (nativeCyclicCanonicalCountLaw r L μ hμ).mass ε →
    EventTVBound
      (mapLaw (nativeCyclicIdealPgwCanvas P G (fun x=>nativePacketSeed (ω x)) r W H d μ hμ)
        nativeCyclicCanvasOptionKey).mass
      (nativeCyclicCanonicalPgwWithFailure r W H L μ hμ).mass
      (ε+3*(seededReferenceProductionDebt r 0 H W H q μ+(H:ℝ)^2*q+M/((1-μ)*(H:ℝ)))) := by
  intro μ hμ u hProfile
  let s (x : Ω) := (nativePacketSeed (ω x)).card
  let F (x : Ω) := forestPlantedPacketRootPairs G (fun x=>nativePacketSeed (ω x)) d x
  let Q (x : Ω) := pathLaw (forestPlantedVisibleKernel (s x) W μ hμ) [] H
  let K (x : Ω) := applyFiniteRandomKernel (Q x) (fun w=>mapLaw
    (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H (F x) (s x) w))
    nativeCyclicCanvasOptionKey)
  let J := nativeCyclicCanonicalPgwKernel r W H L μ hμ
  let cost (x : Ω) := 3*(seededReferenceProductionDebt r (s x) H W H q μ+(H:ℝ)^2*q)
  have hK : EventTVBound (applyFiniteRandomKernel P K).mass (applyFiniteRandomKernel P (J∘u)).mass
      (pathMean P cost) := native_packet_kernel_avg_tv P K (J∘u) cost (fun x=>
        native_clean_physical_pgw_to_canonical_row G r L W H hr hH hR hW q hq h1 hSub d σ (ω x)
          (hClean x) (hSmall x).1 (hSmall x).2)
  have hLaw : mapLaw (nativeCyclicIdealPgwCanvas P G (fun x=>nativePacketSeed (ω x)) r W H d μ hμ)
      nativeCyclicCanvasOptionKey=applyFiniteRandomKernel P K := by
    unfold nativeCyclicIdealPgwCanvas
    dsimp only
    rw [native_prob_kernel_map_out]
    exact forest_apply_finite_kernel_join P _ _
  have hf := native_packet_kernel_apply_tv (mapLaw P u) (nativeCyclicCanonicalCountLaw r L μ hμ) J ε hProfile
  rw [forest_apply_kernel_map_input,←native_cyclic_canonical_pgw_kernel_eq] at hf
  rw [hLaw]
  have hT : 0<(1-μ)*(H:ℝ) := mul_pos (sub_pos.mpr hSub) (Nat.cast_pos.mpr hH)
  let c := seededReferenceProductionDebt r 0 H W H q μ+(H:ℝ)^2*q
  have hC (x : Ω) : cost x=3*(c+(s x:ℝ)/((1-μ)*(H:ℝ))) := by
    unfold cost c seededReferenceProductionDebt
    simp only [Nat.cast_zero,zero_div,add_zero]
    ring
  have hA : pathMean P cost=3*(c+pathMean P (fun x=>(s x:ℝ))/((1-μ)*(H:ℝ))) := by
    unfold pathMean
    simp_rw [hC]
    calc
      _ = 3 * (∑ x, P.mass x * (c + (s x:ℝ)/((1-μ)*(H:ℝ)))) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by
        simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul,←mul_div_assoc,←sum_div]
  have hSum : pathMean P cost≤3*(c+M/((1-μ)*(H:ℝ))) := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hM hT.le) c) (by norm_num)
  intro B
  exact (eventTVBound_triangle hK hf B).trans (by linarith only [hSum])

#print axioms native_clean_physical_pgw_packets_to_canonical
end
end JSP960.CriticalQuery.FixedSample
