module

public import CriticalQueryActualLateNativeCriticalQuenched
@[expose] public section

/-! Keep the actual terminal rank (and therefore its physical graph)
as an observed coordinate. This makes the distinction between the
weaker unmarked mixture and quenched kernel comparison explicit. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.BookPrivateCavity
open scoped Classical Topology
noncomputable section

theorem native_l1_common_outer_exact {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteLaw A) (K L : A→FiniteLaw B) :
    halfMassL1 (join P K) (join P L)=pathMean P (fun a=>halfMassL1 (K a) (L a)) := by
  unfold halfMassL1 Predictable.join pathMean
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro a _
  simp only [←mul_sub,abs_mul,abs_of_nonneg (P.nonneg a),←mul_sum]
  ring

def nativeTunedJointWithHost (n : ℕ) (t : ℝ) (ref : Bool) :
    FiniteLaw (OriginalRank n×NativeQueryCanvas n) :=
  join (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
    (fun z=>if ref then nativeTunedReferenceKernel n z t else nativeTunedActualKernel n z t)

set_option maxHeartbeats 3300000 in
theorem native_0795_joint_host_critical_tv_energy_bound (t γ : ℝ) (hγ : 0<γ) :
    ∀ᶠ n : ℕ in atTop,
      halfMassL1 (nativeTunedJointWithHost n t false) (nativeTunedJointWithHost n t true)≤
        prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+γ := by
  filter_upwards [native_0795_quenched_critical_tv_energy_bound t (γ/2) (γ/2) (by positivity)
    (by positivity)] with n h
  let P := nativeRankSampleLaw n
  let K := fun z=>nativeTunedActualKernel n z t
  let L := fun z=>nativeTunedReferenceKernel n z t
  let u := fun z=>nativeTunedConditionalTV n z t
  let b := nativeTunedConditionalTVBad t (γ/2) n
  have hB (z : OriginalRank n) : u z≤γ/2+bit (b z) := by
    cases hz : b z
    · have hN : u z≤γ/2 := by
        unfold b nativeTunedConditionalTVBad at hz
        change decide (γ/2<u z)=false at hz
        simpa only [decide_eq_false_iff_not,not_lt] using hz
      simpa [hz,bit] using hN
    · have hN : u z≤1 := native_halfMassL1_unit _ _
      exact hN.trans (by simp only [hz,bit,if_true]; linarith only [hγ])
  change halfMassL1 (join (nativeFiniteOutcomeLaw P) K) (join (nativeFiniteOutcomeLaw P) L)≤_
  rw [native_l1_common_outer_exact]
  change pathMean (nativeFiniteOutcomeLaw P) u≤_
  have hM : pathMean (nativeFiniteOutcomeLaw P) u≤
      pathMean (nativeFiniteOutcomeLaw P) (fun z=>γ/2+bit (b z)) := by
    unfold pathMean
    exact sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (hB z) ((nativeFiniteOutcomeLaw P).nonneg z)
  refine hM.trans ?_
  have hEq : pathMean (nativeFiniteOutcomeLaw P) (fun z=>γ/2+bit (b z))=γ/2+prob P b := by
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,(nativeFiniteOutcomeLaw P).total,one_mul]
    rw [←pathMean,native_finite_outcome_probability]
  rw [hEq]
  change prob P b≤_ at h
  linarith only [h]

def nativeFullTerminalPairs (n : ℕ) (z : OriginalRank n) : Finset (Fin n×Fin n) :=
  literalInducedPairs (terminalSampleHost n z) univ

/-- One may keep the whole terminal graph as an observed condition.
The reference replaces only the small query, not that graph. -/
theorem native_0795_joint_terminal_graph_critical_tv_energy_bound (t γ : ℝ) (hγ : 0<γ) :
    ∀ᶠ n : ℕ in atTop,
      let read := Prod.map (nativeFullTerminalPairs n) (id : NativeQueryCanvas n→NativeQueryCanvas n)
      halfMassL1 (mapLaw (nativeTunedJointWithHost n t false) read)
        (mapLaw (nativeTunedJointWithHost n t true) read)≤
        prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+γ := by
  filter_upwards [native_0795_joint_host_critical_tv_energy_bound t γ hγ] with n h
  intro read
  exact (halfMassL1_mapLaw_contraction _ _ read).trans h

#print axioms native_0795_joint_terminal_graph_critical_tv_energy_bound
#print axioms native_0795_joint_host_critical_tv_energy_bound
end
end JSP960.CriticalQuery.FixedSample

