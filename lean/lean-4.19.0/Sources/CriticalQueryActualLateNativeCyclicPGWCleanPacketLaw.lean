module

public import CriticalQueryActualLateNativeCyclicJanossyWindow0795
public import CriticalQueryActualLateNativeCyclicPacketConditionRates
public import CriticalQueryActualLateNativeCyclicLambdaBound0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section
universe u

def nativeCyclicLawOnGood {Ω : Type u} [Fintype Ω] (P : FiniteLaw Ω)
    (good : Ω→Prop) [DecidablePred good] (hP : 0<eventProb P good) : FiniteLaw {u : Ω//good u} := {
  mass := fun w=>(nativeConditionalFiniteLaw P good hP).mass w.val
  nonneg := fun w=>(nativeConditionalFiniteLaw P good hP).nonneg w.val
  total := by
    let Q := nativeConditionalFiniteLaw P good hP
    have hU : (univ : Finset {u : Ω // good u})=(univ : Finset Ω).subtype good := by
      ext x
      simp
    change (∑ w : {u : Ω // good u},Q.mass w.val)=1
    rw [hU,sum_subtype_eq_sum_filter,sum_filter,←Q.total]
    apply sum_congr rfl
    intro w _
    by_cases h : good w
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      unfold Q
      rw [native_conditional_mass_at,ite_eq_right h] }

theorem native_cyclic_law_on_good_mean {Ω : Type u} [Fintype Ω] (P : FiniteLaw Ω)
    (good : Ω→Prop) [DecidablePred good] (hP : 0<eventProb P good) (f : Ω→ℝ) :
    pathMean (nativeCyclicLawOnGood P good hP) (fun w=>f w.val)=
        pathMean (nativeConditionalFiniteLaw P good hP) f := by
  let Q := nativeConditionalFiniteLaw P good hP
  have hU : (univ : Finset {u : Ω // good u})=(univ : Finset Ω).subtype good := by
    ext x
    simp
  change (∑ w : {u : Ω // good u},Q.mass w.val*f w.val)=∑ w,Q.mass w*f w
  rw [hU,sum_subtype_eq_sum_filter (fun w=>Q.mass w*f w),sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases h : good w
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    unfold Q
    rw [native_conditional_mass_at,ite_eq_right h,zero_mul]

theorem native_cyclic_event_complement_mass {Ω : Type u} [Fintype Ω] (P : FiniteLaw Ω)
    (good : Ω→Prop) : eventProb P good+eventProb P (fun w=>¬good w)=1 := by
  unfold eventProb
  rw [←sum_add_distrib,←P.total]
  apply sum_congr rfl
  intro w _
  by_cases h : good w <;> simp [h]

set_option maxHeartbeats 6300000 in
theorem native_0795_cyclic_clean_packet_production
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
    let rb := 12288/R^2/(1-((r:ℝ)/Fintype.card V)*lam)
    ∃ hp : 0<eventProb P good,
      eventProb P (fun w=>¬good w)≤ε ∧
      ∀ x,pathMean (nativeCyclicLawOnGood P good hp) (fun w=>if x∈nativePacketSeed w.val then 1 else 0)≤2*rb := by
  let e := min ε (1/2)
  have he : 0<e := lt_min hε (by norm_num)
  have he' : e≤1/2 := min_le_right _ _
  filter_upwards [native_cyclic_packet_numeric_tails 1 e (by norm_num) he,
    eventually_ge_atTop (4:ℝ)] with R hSc hR
  intro V _ _ G _ r lam φ hVlo hVhi hrHi hDeg hlam hφ' hνg hRet L M K a P good rb
  let q := (r:ℝ)/Fintype.card V
  let ν := q*lam
  let b := 12288/R^2
  let C := (1572864:ℝ)
  have hR0 : 0<R := by linarith only [hR]
  have hR1 : 1≤R := by linarith only [hR]
  have hV : 0<(Fintype.card V:ℝ) := (show 0<R^2/2 by positivity).trans_le hVlo
  have hq : 0≤q := by unfold q; positivity
  have hqU : q≤4/R := by
    refine (div_le_div_of_nonneg_right hrHi hV.le).trans ?_
    exact (div_le_div_of_nonneg_left (show 0≤2*R by positivity) (by positivity) hVlo).trans_eq
      (by field_simp;ring)
  have hq1 : q≤1 := hqU.trans ((div_le_iff₀ hR0).mpr (by linarith only [hR]))
  have hν1 : ν<1 := sub_pos.mp ((show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hνg)
  have hLen (l : ℕ) (hl : l∈K) : 3≤l∧l≤M := by
    have hp := mem_filter.mp hl
    exact ⟨hp.2,Nat.le_of_lt_succ (mem_range.mp hp.1)⟩
  let L₀ := ⌈R^(21/200:ℝ)⌉₊
  obtain ⟨_,hM,_,_,_,_,_,hPacket,_⟩ := hSc
  have hM' : (M:ℝ)≤2*R^(21/100:ℝ) := hM
  have hB₀ : 0≤b := by unfold b; positivity
  have hB₁ : (Fintype.card V:ℝ)*b≤12288 := by
    have ht := mul_le_mul_of_nonneg_right hVhi hB₀
    exact ht.trans_eq (by unfold b; field_simp)
  obtain ⟨hΛ,_,_⟩ := native_cyclic_perron_packet_budgets G K r M L₀ hLen lam b
    hlam hB₀ φ hφ' hRet hν1
  have hΛ' : (∑ X,a X)≤100000*R^(11/100:ℝ) := by
    refine hΛ.trans ?_
    have h := native_split_cyclic_lambda_bound R hR1 M hM'
    have h' := mul_le_mul hB₁ h (by positivity) (by norm_num : (0:ℝ)≤12288)
    nlinarith only [h',show 0≤R^(11/100:ℝ) by positivity]
  have hPow := native_cyclic_packet_rates_scale R (Fintype.card V) ν hR0 hVhi hνg
  have hrb : 0≤rb := div_nonneg hB₀ (sub_pos.mpr hν1).le
  have hRoot (x : V) :
      (∑ U∈(univ : Finset (Finset V)).filter (fun U=>x∈U),a U)≤rb := by
    have hE : (∑ U∈(univ : Finset (Finset V)).filter (fun U=>x∈U),a U)=
        forestBridgeRootWeight (forestCoreCatalogLengths G K) q x := by
      rw [sum_filter]
      unfold forestBridgeRootWeight a forestCoreNativeActivity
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
    rw [hE]
    exact forest_root_weight_from_return G K M hLen q lam ν b φ hq hlam rfl hν1 hB₀
      (fun x=>(hφ' x).ne') x (hRet x)
  have hVabs : (Fintype.card V:ℝ)*(1+2*R)*rb^2≤R^2*(1+2*R)*(C*R^(-359/200:ℝ))^2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hVhi (by positivity))
      (pow_le_pow_left₀ hrb hPow.1 2) (by positivity) (by positivity)
  have hSquare := native_cyclic_catalogue_square_sum G K r (fun l h=> (hLen l h).1) hq1
  have hDup : (∑ U,(a U)^2)≤(4/R)^3*(100000*R^(11/100:ℝ)) :=
    hSquare.trans (mul_le_mul (pow_le_pow_left₀ hq hqU 3) hΛ' (sum_nonneg
      (fun i _=>forest_core_native_activity_nonneg G K r i)) (by positivity))
  have hPacketPaid : eventProb P (fun w=>¬good w)≤e := by
    have h := native_cyclic_clean_packet_probability G K r L rb (2*R) (by positivity)
      hrb hDeg hRoot
    have hL0 : 0<L := by unfold L; positivity
    have hSeed' : (∑ U,(U.card:ℝ)*a U)/L≤C*R^(41/200:ℝ)/L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      have heq : (∑ i : Finset V,(i.card:ℝ)*a i)=
          ∑ i∈forestCoreCatalogLengths G K,(i.card:ℝ)*q^i.card := by
        rw [show forestCoreCatalogLengths G K=univ.filter
          (fun F=>F∈forestCoreCatalogLengths G K) by ext; simp,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hI : i∈forestCoreCatalogLengths G K <;> simp [a,forestCoreNativeActivity,hI,q]
      rw [heq]
      exact (forest_core_first_length_intensity G K M hLen q ν
        ((Fintype.card V:ℝ)*b) hq (by positivity) hν1 (by positivity)
        (fun j hj=>native_perron_bounded_return_trace G q lam b hq hlam φ hφ' hRet
          (j+1) (by omega))).trans hPow.2
    exact h.trans ((add_le_add (add_le_add hDup hVabs) hSeed').trans hPacket)
  have hGood : 1/2≤eventProb P good := by linarith only [native_cyclic_event_complement_mass P good,hPacketPaid,he']
  have hp : 0<eventProb P good := (by norm_num : 0<(1:ℝ)/2).trans_le hGood
  refine ⟨hp,hPacketPaid.trans (min_le_left _ _),?_⟩
  intro x
  rw [native_cyclic_law_on_good_mean P good hp (fun w=>if x∈nativePacketSeed w then (1:ℝ) else 0)]
  exact (native_cyclic_good_packet_root_rate a (forest_core_native_activity_nonneg G K r)
    good hp hGood x).trans (mul_le_mul_of_nonneg_left (hRoot x) (by norm_num))

#print axioms native_0795_cyclic_clean_packet_production
end
end JSP960.CriticalQuery.FixedSample

