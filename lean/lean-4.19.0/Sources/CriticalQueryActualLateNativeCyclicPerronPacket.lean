module

public import CriticalQueryActualLateNativeCyclicPerronIntensity
public import CriticalQueryTrueResidualForestNativeCoreBridgeRoot
public import CriticalQueryActualLateNativeCyclicPacketBounds
public import CriticalQueryActualLateNativeLongCorePerron
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_perron_bounded_return_trace (G : SimpleGraph V) (q lam B : ℝ)
    (hq : 0≤q) (hl : 0<lam) (φ : V→ℝ) (hφ : ∀ x,0<φ x)
    (hReturn : ∀ x l,3≤l→forestKernelIterate univ
      (forestPerronTransition (forestAdjMatrix G) lam φ) (forestPointAtom x) l x≤B)
    (l : ℕ) (hl3 : 3≤l) :
    q^l*forestWalkTrace univ (forestAdjMatrix G) l≤((Fintype.card V:ℝ)*B)*(q*lam)^l := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0<l by omega).ne'
  unfold forestWalkTrace
  rw [mul_sum]
  simp_rw [←forest_cyclic_root_mass_eq_return,forest_perron_root_mass_exact
    (forestAdjMatrix G) lam φ hl.ne' (fun x=>(hφ x).ne')]
  have h (x : V) : q^(m+1)*(lam^(m+1)*forestKernelIterate univ
        (forestPerronTransition (forestAdjMatrix G) lam φ) (forestPointAtom x) (m+1) x)
      ≤B*(q*lam)^(m+1) := by
    rw [mul_pow,←mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hReturn x (m+1) hl3) (by positivity)
  refine (sum_le_sum (fun x _=>h x)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Nat.succ_eq_add_one]
  ring

theorem native_cyclic_perron_packet_budgets
    (G : SimpleGraph V) (K : Finset ℕ) (r M L : ℕ)
    (hK : ∀ l∈K,3≤l∧l≤M) (lam B : ℝ)
    (hl : 0<lam) (hB : 0≤B) (φ : V→ℝ) (hφ : ∀ x,0<φ x)
    (hReturn : ∀ x l,3≤l→forestKernelIterate univ
      (forestPerronTransition (forestAdjMatrix G) lam φ) (forestPointAtom x) l x≤B)
    (hν : ((r:ℝ)/Fintype.card V)*lam<1) :
    let q := (r:ℝ)/Fintype.card V
    let ν := q*lam
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    (∑ C,a C)≤((Fintype.card V:ℝ)*B)*((L+1:ℕ)+(M+1:ℕ)/(L+1:ℝ)) ∧
    (∀ x,pathMean P (fun w=>if x∈nativePacketSeed w then (1:ℝ) else 0)≤B/(1-ν)) ∧
    (∀ J : ℝ,0<J→eventProb P (fun w=>J<(nativePacketSeed w).card)≤
      ((Fintype.card V:ℝ)*B)/((1-ν)*J)) := by
  classical
  intro q ν a P
  have hq : 0≤q := by unfold q; positivity
  have hν0 : 0≤ν := by unfold ν; positivity
  have hTrace (l : ℕ) (hl3 : 3≤l) :
      q^l*forestWalkTrace univ (forestAdjMatrix G) l≤((Fintype.card V:ℝ)*B)*ν^l :=
    native_perron_bounded_return_trace G q lam B hq hl φ hφ hReturn l hl3
  refine ⟨?_,?_,?_⟩
  · change (∑ C,forestCoreNativeActivity G K r C)≤_
    rw [forest_core_native_activity_sum]
    exact forest_cyclic_catalogue_intensity_split G K M L hK q ν _ hq hν0 (show ν≤1 from hν.le)
      (by positivity) (fun l hL=>hTrace l (hK l hL).1)
  · intro x
    refine (forest_packet_seed_mean (id : Finset V→Finset V) a
      (forest_core_native_activity_nonneg G K r) x).trans ?_
    have hS : (∑ i∈univ.filter (fun i=>x∈i),a i)=
        forestBridgeRootWeight (forestCoreCatalogLengths G K) q x := by
      unfold forestBridgeRootWeight a forestCoreNativeActivity
      rw [sum_filter]
      have hFilter : (∑ i∈forestCoreCatalogLengths G K,q^i.card*(if x∈i then 1 else 0))=
          ∑ i∈(univ : Finset (Finset V)).filter (fun F=>F∈forestCoreCatalogLengths G K),
            q^i.card*(if x∈i then 1 else 0) := by
        have hh : forestCoreCatalogLengths G K=univ.filter
            (fun F=>F∈forestCoreCatalogLengths G K) := by ext; simp
        exact congrArg (fun T : Finset (Finset V)=>∑ i∈T,q^i.card*(if x∈i then 1 else 0)) hh
      rw [hFilter,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hI : i∈forestCoreCatalogLengths G K <;> by_cases hx : x∈i <;> simp [hI,hx,q]
    change (∑ i∈univ.filter (fun i=>x∈i),a i)≤_
    rw [hS]
    exact forest_root_weight_from_return G K M hK q lam ν B φ hq hl rfl hν hB
      (fun x=>(hφ x).ne') x (hReturn x)
  · intro J hJ
    refine (forest_packet_seed_size_tail (id : Finset V→Finset V) a
      (forest_core_native_activity_nonneg G K r) J hJ).trans ?_
    have hS : (∑ i : Finset V,(i.card:ℝ)*a i)=
        ∑ i∈forestCoreCatalogLengths G K,(i.card:ℝ)*q^i.card := by
      rw [show forestCoreCatalogLengths G K=univ.filter
        (fun F=>F∈forestCoreCatalogLengths G K) by ext; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hI : i∈forestCoreCatalogLengths G K <;> simp [a,forestCoreNativeActivity,hI,q]
    change (∑ i : Finset V,(i.card:ℝ)*a i)/J≤_
    rw [hS,←div_div]
    apply div_le_div_of_nonneg_right _ hJ.le
    exact forest_core_first_length_intensity G K M hK q ν _ hq hν0 hν (by positivity)
      (fun j hj=>hTrace (j+1) (by omega))

#print axioms native_cyclic_perron_packet_budgets
end
end JSP960.CriticalQuery.FixedSample

