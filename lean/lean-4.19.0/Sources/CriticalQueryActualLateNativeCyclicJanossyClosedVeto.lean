module

public import CriticalQueryActualLateNativeCyclicJanossyRoom
public import CriticalQueryActualLateNativeCyclicJanossyScalars
public import CriticalQueryTrueResidualForestNativeCoreJanossyCompare
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
theorem native_closed_planted_janossy_veto
    (G : SimpleGraph V) [DecidableRel G.Adj] (r n M : ℕ) (hr : r≤Fintype.card V)
    (hV : 0<Fintype.card V) (K : Finset ℕ) (hLen : ∀ l∈K,3≤l∧l≤M)
    (w : ForestCorePacket V) (S : Finset V) (hS : S.card=r)
    (D : ℝ) (hD : 0≤D) (hDeg : ∀x,degreeReal G x≤D)
    (hK : (forestCorePacketNonzero w).biUnion id⊆S)
    (hClose : active (forestPlantedTapeEnd G (forestCorePacketCursor r hr w) n
      (forestPlantedEagerTape G (forestCorePacketCursor r hr w) S n)).state.queue=[])
    (x v Λmax ζ : ℝ) (hx : 0≤x) (hx1 : x≤1/3)
    (hCut : (((forestCorePacketNonzero w).biUnion id).card:ℝ)+(n:ℝ)*D≤x*(Fintype.card V:ℝ))
    (hSmall : (M:ℝ)*(3*x)≤1/2) (hv : 0≤v) (hv1 : v≤1/2)
    (hSite : ((r:ℝ)/Fintype.card V)*(1+3*x)≤v)
    (hΛ : (∑ A,forestCoreNativeActivity G K r A)≤Λmax)
    (hExp : Λmax+ζ≤((r-n:ℕ):ℝ)*x^2/8) :
    let T := forestCorePacketCursor r hr w
    let F := forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)
    let H := F.state.unseen
    let Λ := ∑ A,forestCoreNativeActivity G K r A
    let fail := (6*(M:ℝ)*x+4*v^3)*Λmax+Real.exp (-ζ)
    (1-fail)*Real.exp (-Λ)≤sliceMean H (r-F.state.processed.card)
      (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun A=>A⊆H))) := by
  classical
  intro T F H Λ fail
  obtain ⟨hQuota,hQuotaLow,hRoom⟩:=native_cyclic_closed_planted_room G r n hr w S hS D hD hDeg hK hClose
  let s := r-F.state.processed.card
  let q := (r:ℝ)/Fintype.card V
  let qHi := ((s:ℝ)/H.card)*(1+x)
  have hV' : 0<(Fintype.card V:ℝ) := by exact_mod_cast hV
  have hH : (1-x)*(Fintype.card V:ℝ)≤(H.card:ℝ) := by nlinarith only [hCut,hRoom]
  have hH' : 0<H.card := by
    have h := (mul_pos (show 0<1-x by linarith) hV').trans_le hH
    exact_mod_cast h
  have hInfl : qHi≤q*(1+3*x) :=
    native_short_core_frontier_inflation _ _ _ _ x hV' (by positivity)
      (by exact_mod_cast Nat.sub_le r F.state.processed.card) hx hx1 hH
  have hVg : qHi≤v := hInfl.trans hSite
  have hSLo : ((r-n:ℕ):ℝ)≤s := by exact_mod_cast hQuotaLow
  have hΛ0 : 0≤Λ := sum_nonneg (fun A _=>forest_core_native_activity_nonneg G K r A)
  have hExp' : Λ+ζ≤(s:ℝ)*x^2/8 := by
    have h := mul_le_mul_of_nonneg_right hSLo (sq_nonneg x)
    linarith only [h,hΛ,hExp]
  change F.quota=s at hQuota
  have hVal : s≤H.card := by rw [←hQuota]; exact F.valid
  have hA := forest_physical_hole_relative_veto_lower G H K M s hVal hH' hLen
    q (3*x) x qHi (by positivity) (by positivity) hx (by linarith) rfl
    (by positivity) (hVg.trans hv1) hInfl
  have hVeto := native_short_core_veto_scale M Λ (3*x) s x qHi ζ hΛ0
    (by positivity) hSmall (by positivity) hExp'
  have hPower := pow_le_pow_left₀ (show 0≤qHi by positivity) hVg 3
  have hW : (2*(M:ℝ)*(3*x)+4*qHi^3)*Λ≤(6*(M:ℝ)*x+4*v^3)*Λmax := by
    apply mul_le_mul _ hΛ hΛ0 (by positivity)
    linarith only [hPower]
  have hBound : (((1+3*x)^M-1)+2*qHi^3*(1+3*x)^M)*Λ+
       Real.exp (Λ-(s:ℝ)*x^2/8)≤fail := hVeto.trans (add_le_add_right hW _)
  have hΛE : Λ=∑ A∈forestCoreCatalogLengths G K,q^A.card := forest_core_native_activity_sum G K r
  dsimp only at hA
  rw [←hΛE] at hA
  refine le_trans ?_ hA
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  linarith only [hBound]

#print axioms native_closed_planted_janossy_veto
end
end JSP960.CriticalQuery.FixedSample

