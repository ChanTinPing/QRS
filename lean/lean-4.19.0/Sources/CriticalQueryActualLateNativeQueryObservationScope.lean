module

public import CriticalQueryActualLateNativeQueryObservationAtoms
@[expose] public section

/-! The reported vertices are numbered by sample position. Knowing
the actual host is allowed; revealing the physical-address map is not. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

/-- Any randomized assay of the compared observables is allowed,
including one which sees the terminal graph and adaptively reads sample
adjacency. The transcript need not use a predetermined query mask. -/
theorem native_0795_randomized_observer_tv (t : ℝ) (Y : ℕ→Type*)
    [∀ n,Fintype (Y n)] [∀ n,DecidableEq (Y n)]
    (K : (n : ℕ)→(Finset (Fin n×Fin n) × NativeQueryCanvas n)→FiniteLaw (Y n)) :
    Tendsto (fun n=>halfMassL1
      (applyFiniteRandomKernel (nativeTunedJointWithTerminalGraph n t false) (K n))
      (applyFiniteRandomKernel (nativeTunedJointWithTerminalGraph n t true) (K n)))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (native_0795_joint_terminal_graph_critical_tv t)
    (Eventually.of_forall fun _=>halfMassL1_nonneg _ _)
    (Eventually.of_forall fun _=>mass_l1_common_random_kernel_contracts _ _ _)

/-- If the retained addresses are in the observation, the true adjacency
is a deterministic function of that observation. Its distance from a
conditionally generated candidate is at least the failure probability of
literal consistency. -/
theorem native_query_revealed_consistency_tv_lower
    {H Y : Type*} [Fintype H] [Fintype Y] [DecidableEq H] [DecidableEq Y]
    (P : FiniteLaw H) (f : H→Y) (Q : H→FiniteLaw Y) (b : ℝ) (h : ∀ h,(Q h).mass (f h)≤b) :
    1-b≤halfMassL1 (mapLaw P (fun h=>(h,f h))) (join P Q) := by
  classical
  let A : H×Y→Prop := fun z=> z.2=f z.1
  let U := mapLaw P (fun h=>(h,f h))
  let V := join P Q
  have hT : eventProb U A=1 := by
    rw [native_eventProb_mapLaw_pullback]
    have he : A ∘ (fun h=>(h,f h))=(fun _ : H=>True) := by
      funext x
      exact propext ⟨fun _=>trivial,fun _=>rfl⟩
    rw [he,eventProb_true]
  have hV : eventProb V A≤b := by
    rw [native_eventProb_join_exact]
    have he (z : H) : eventProb (Q z) (fun y=>A (z,y))=(Q z).mass (f z) := by
      change eventProb (Q z) (fun y=>y=f z)=_
      exact native_eventProb_atom_mass (Q z) (f z)
    simp_rw [he]
    unfold pathMean
    refine (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (h z) (P.nonneg z))).trans_eq ?_
    rw [←sum_mul,P.total,one_mul]
  let S : Finset (H×Y) := @Finset.filter _ A (Classical.decPred A) univ
  have hD := eventTV_of_halfMassL1 U V S
  have hD' : |eventProb U A-eventProb V A|≤halfMassL1 U V := by
    simpa only [S,eventProb,sum_filter] using hD
  rw [hT] at hD'
  linarith only [hV,hD',(le_abs_self (1-eventProb V A))]

theorem native_reference_atom_critical_corridor (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (hh : q≤1/2) (hc : (1:ℝ)/2≤(k:ℝ)*q) (hc' : (k:ℝ)*q≤3/2)
    (F : Finset (Fin k×Fin k)) :
    (nativeERResidualOrdinalLaw k q hq h1).mass F≤3*Real.exp (-((k:ℝ)-1)/4) := by
  have hRaw := Nat.choose_le_pow_div (α:=ℝ) 3 k
  norm_num at hRaw
  have hSum := mul_le_mul_of_nonneg_right hRaw (pow_nonneg hq.le 3)
  have hν := pow_le_pow_left₀ (show 0≤(k:ℝ)*q by positivity) hc' 3
  rw [mul_pow] at hν
  have hK : (k.choose 3:ℝ)*q^3≤(3:ℝ)/5 := by nlinarith only [hSum,hν]
  have hz : 0<1-(k.choose 3:ℝ)*q^3 := by linarith only [hK]
  have ha := native_reference_labelled_atom_upper k q hq h1 hh hz F
  have hf : (1-q)^k.choose 2≤Real.exp (-((k:ℝ)-1)/4) := by
    have hqL : 1-q≤Real.exp (-q) := by simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-q)
    refine (pow_le_pow_left₀ (sub_nonneg.mpr h1.le) hqL _).trans ?_
    rw [←Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hk1 : 1≤k := by
      by_contra h
      have hk0 : k=0 := by omega
      simp only [hk0,Nat.cast_zero,zero_mul] at hc
      linarith only [hc]
    have hK1 : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk1)
    rw [Nat.cast_choose_two]
    have hB := mul_le_mul_of_nonneg_right hc hK1
    nlinarith only [hB]
  refine ha.trans ?_
  refine (div_le_div_of_nonneg_right hf hz.le).trans ?_
  apply (div_le_iff₀ hz).mpr
  have he := Real.exp_pos (-((k:ℝ)-1)/4)
  nlinarith only [mul_le_mul_of_nonneg_left hK he.le,he]

/-- The observed state H may contain the host and the chosen ordered host
addresses. Direct ER on the sample labels then has a distance lower bound
tending to one with the number of labels. -/
theorem native_revealed_labels_critical_tv_lower
    {H : Type*} [Fintype H] [DecidableEq H] (P : FiniteLaw H) (k : ℕ)
    (f : H→Finset (Fin k×Fin k)) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (hh : q≤1/2) (hc : (1:ℝ)/2≤(k:ℝ)*q) (hc' : (k:ℝ)*q≤3/2) :
    1-3*Real.exp (-((k:ℝ)-1)/4)≤halfMassL1 (mapLaw P (fun h=>(h,f h)))
      (join P (fun _=>nativeERResidualOrdinalLaw k q hq h1)) :=
  native_query_revealed_consistency_tv_lower P f _ _ (fun h=>
    native_reference_atom_critical_corridor k q hq h1 hh hc hc' (f h))

#print axioms native_0795_randomized_observer_tv
#print axioms native_revealed_labels_critical_tv_lower
end
end JSP960.CriticalQuery.FixedSample

