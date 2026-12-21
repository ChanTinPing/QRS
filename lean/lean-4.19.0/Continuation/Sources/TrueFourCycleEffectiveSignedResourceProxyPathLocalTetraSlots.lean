module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualCoarseProduction
public import TrueFourCycleEffectiveSignedResourceProxyTetraActualRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedTail
public import BookPrivateCavitySameMStaticTrueDegreeGateTripleCut
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.PrefixMixture
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- Existing verified six-port production bound, now with the actual
fixed seed's triple-common-neighbour cap. The global K4-count gate is
not used to bound any one physical slot. -/
theorem effective_proxy_tetra_accepted_local_slots :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let D := lowerCommonD n
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      ∀ (T : Offer) (i : Fin 3),Eligible g T →
      ∀ {U V : ℝ},0≤U→0≤V→V≤U →
      let t := effectiveLinkPhysicalTime D U
      let s := effectiveLinkPhysicalTime D V
      t∈Icc (0:ℝ) 1→s∈Icc (0:ℝ) 1 →
      |effectiveProxyMixedActiveTetra n T i h t s|≤(1792*(r:ℝ)/D^2)*Real.exp (-V) ∧
      |effectiveProxyMixedNeutralTetra n T i h s|≤512*(r:ℝ)/D^2 := by
  classical
  filter_upwards [effective_proxy_tetra_actual_cell_coarse_production,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hB hNum hn
  intro r h g D hg hHost T i hT U V hU hV hVU t s ht hs
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  have hLate := degree_gate_early_cut_le_shared n hn
  have hTri : ¬degreeGateTripleLarge n r g := fun H=>hg.2 (Or.inr ⟨hLate,H⟩)
  have hc : T.c<n := hHost.bounded _ (List.mem_toFinset.mpr hT.2.1)
  let a : Fin n := ⟨T.a,T.ab.trans (T.bc.trans hc)⟩
  let b : Fin n := ⟨T.b,T.bc.trans hc⟩
  let c : Fin n := ⟨T.c,hc⟩
  have hab : a≠b := fun H=>T.ab.ne (congrArg Fin.val H)
  have hac : a≠c := fun H=>(T.ab.trans T.bc).ne (congrArg Fin.val H)
  have hbc : b≠c := fun H=>T.bc.ne (congrArg Fin.val H)
  let p := nativeGateRootOrder T (nativePhysicalRoleSwap i)
  let pI := native_gate_root_order_injective T (nativePhysicalRoleSwap i)
  let q := p∘nativeNeutralRootPerm
  let qI := pI.comp nativeNeutralRootPerm.injective
  have hPort (z : Fin n) (hz : (OwnedMarkedCore.tetra z.val).valid T g (p 0).val) :
      EffectiveProxyTetraCellBand n T z.val h D :=
    hB T z.val h ⟨hHost,hz⟩
  have H := effective_proxy_native_tetra_pointwise_roster n r T p q pI qI h a b c
    (by rfl) hab hac hbc hTri hD hU hV hVU ht hs hPort
  have hQV := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV)
  have hExp : Real.exp (-U)*Real.exp U=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  constructor
  · unfold effectiveProxyMixedActiveTetra
    simp only [←Fin.sum_univ_eq_sum_range]
    refine H.1.trans ?_
    calc
      _ = (1792*(r:ℝ)/D^2)*(Real.exp (-V))^2*(Real.exp (-U)*Real.exp U) := by ring
      _ = (1792*(r:ℝ)/D^2)*(Real.exp (-V))^2 := by rw [hExp,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_of_le_one_right (Real.exp_nonneg _) hQV)
        (by positivity)
  · unfold effectiveProxyMixedNeutralTetra
    simp only [←Fin.sum_univ_eq_sum_range]
    exact (H.2.trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (show 0≤512/D^2 by positivity) hQV) (Nat.cast_nonneg r))).trans_eq (by ring)

#print axioms effective_proxy_tetra_accepted_local_slots
end
end JSP960.TrueFourCycle
