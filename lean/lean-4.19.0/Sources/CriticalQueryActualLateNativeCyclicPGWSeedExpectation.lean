module

public import CriticalQueryActualLateNativeCyclicPGWCleanPacketLaw
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section
universe u

theorem native_packet_seed_card_mean_exact {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] (P : FiniteLaw Ω) (S : Ω→Finset V) :
    pathMean P (fun x=>(S x).card)=
      ∑ v : V,pathMean P (fun x=>if v∈S x then (1:ℝ) else 0) := by
  have hCard (x : Ω) : ((S x).card:ℝ)=∑ v : V,if v∈S x then (1:ℝ) else 0 := by
    have hF : (univ : Finset V).filter (fun v=>v∈S x)=S x := by ext v; simp
    have he := Finset.sum_filter (s:=(univ : Finset V)) (p:=fun v=>v∈S x) (fun _=>(1:ℝ))
    rw [hF,sum_const,nsmul_eq_mul,mul_one] at he
    refine he.trans ?_
    exact sum_congr rfl (fun v _=>by by_cases hv : v∈S x <;> simp [hv])
  unfold pathMean
  simp_rw [hCard,mul_sum]
  exact sum_comm

theorem native_packet_seed_mean_of_site_bounds {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (P : FiniteLaw Ω) (S : Ω→Finset V) (R ν : ℝ) (hR : 0<R) (hν : ν<1)
    (hCard : (Fintype.card V:ℝ)≤R^2)
    (h : ∀ v,pathMean P (fun x=>if v∈S x then (1:ℝ) else 0)≤2*(12288/R^2/(1-ν))) :
    pathMean P (fun x=>(S x).card)≤24576/(1-ν) := by
  rw [native_packet_seed_card_mean_exact]
  calc
    _ ≤ ∑ _ : V,2*(12288/R^2/(1-ν)) := sum_le_sum (fun v _=>h v)
    _ = (Fintype.card V:ℝ)*(2*(12288/R^2/(1-ν))) := by simp
    _ ≤ R^2*(2*(12288/R^2/(1-ν))) := mul_le_mul_of_nonneg_right hCard (by have : 0 < 1-ν := sub_pos.mpr hν; positivity)
    _ = _ := by field_simp [hR.ne',sub_ne_zero.mpr hν.ne']; ring

theorem native_packet_seed_0795_reach_debt {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (P : FiniteLaw Ω) (S : Ω→Finset V) (R A μ ν H : ℝ) (hR : 0<R) (hA : 0<A)
    (hH : A*R^(41/100:ℝ)≤H) (hμ : R^(-41/200:ℝ)/128≤1-μ) (hν : R^(-41/200:ℝ)/128≤1-ν)
    (hSeed : pathMean P (fun x=>(S x).card)≤24576/(1-ν)) :
    pathMean P (fun x=>(S x).card)/((1-μ)*H)≤402653184/A := by
  let d := R^(-41/200:ℝ)/128
  have hd : 0<d := by unfold d; positivity
  have hμ0 : 0<1-μ := hd.trans_le hμ
  have hν0 : 0<1-ν := hd.trans_le hν
  have hH0 : 0<H := (show 0<A*R^(41/100:ℝ) by positivity).trans_le hH
  have hDen : 0<(1-μ)*H := mul_pos hμ0 hH0
  have hProd : d^2*(A*R^(41/100:ℝ))≤(1-ν)*((1-μ)*H) := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul hν (mul_le_mul hμ hH (by positivity) hμ0.le)
      (by positivity) hν0.le
  have hEq : d^2*(A*R^(41/100:ℝ))=A/16384 := by
    unfold d
    calc
      _ = (A/16384)*((R^(-41/200:ℝ)*R^(-41/200:ℝ))*R^(41/100:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hR,←Real.rpow_add hR]; norm_num
  rw [hEq] at hProd
  refine (div_le_div_of_nonneg_right hSeed hDen.le).trans ?_
  rw [div_div]
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤24576) (by positivity : 0<A/16384) hProd).trans_eq ?_
  field_simp [hA.ne']; ring

set_option maxHeartbeats 2400000 in
theorem native_0795_cyclic_clean_packet_seed_expectation
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (V : Type u) [Fintype V] [DecidableEq V],
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (r : ℕ) (lam : ℝ) (φ : V→ℝ),
    R^2/2≤(Fintype.card V:ℝ)→(Fintype.card V:ℝ)≤R^2→(r:ℝ)≤2*R→
    (∀ x,degreeReal G x≤2*R)→
    0<lam→(∀ x,0<φ x)→
    R^(-41/200:ℝ)/128≤1-((r:ℝ)/Fintype.card V)*lam→
    (∀ x l,3≤l→forestKernelIterate univ
      (forestPerronTransition (forestAdjMatrix G) lam φ) (forestPointAtom x) l x≤12288/R^2)→
    let L := R^(21/100:ℝ)
    let M := ⌈L⌉₊
    let K := (range (M+1)).filter (fun l=>3≤l)
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    let good := NativeCyclicCleanPacket G K L
    let ν := ((r:ℝ)/Fintype.card V)*lam
    ∃ hp : 0<eventProb P good,
      eventProb P (fun w=>¬good w)≤ε ∧
      pathMean (nativeCyclicLawOnGood P good hp) (fun w=>(nativePacketSeed w.val).card)≤24576/(1-ν) := by
  filter_upwards [native_0795_cyclic_clean_packet_production ε hε,eventually_ge_atTop (1:ℝ)] with R h hR
  intro V _ _ G _ r lam φ hVlo hVhi hrHi hDeg hlam hφ hν hRet L M K a P good ν
  obtain ⟨hp,hProb,hSite⟩ := h V G r lam φ hVlo hVhi hrHi hDeg hlam hφ hν hRet
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hν1 : ν<1 := sub_pos.mp ((show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hν)
  exact ⟨hp,hProb,native_packet_seed_mean_of_site_bounds (nativeCyclicLawOnGood P good hp)
    (fun w=>nativePacketSeed w.val) R ν hR0 hν1 hVhi hSite⟩

#print axioms native_packet_seed_card_mean_exact
#print axioms native_packet_seed_0795_reach_debt
#print axioms native_0795_cyclic_clean_packet_seed_expectation
end
end JSP960.CriticalQuery.FixedSample
