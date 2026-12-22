module

public import TrueFourCycleThinEmptyLongCoefficient
public import TrueFourCycleThinPositiveOldLongPrice
public import TrueFourCycleIndependentOffNativeTrueLongRootForkClockEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinEmptyOldLongBank (N d J L : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  (offNativeRootForkLongLengths J L).biUnion fun w=>offThinEmptyCell N d w.1 w.2 G base true

def offThinEmptyOldLongScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (z∈offThinEmptyOldLongBank N d J L G base)) true

def offThinEmptyOldClockCharge (J : ℕ) (h : ℝ) : ℝ :=
  ((8:ℝ)/3*((J+1:ℕ):ℝ)/h)*Real.exp (2*degreeGateNormHorizon h)

theorem off_thin_empty_old_long_lengths_mem (J L : ℕ) (w : ℕ×ℕ) :
    w∈offNativeRootForkLongLengths J L ↔ w.1+w.2≤J ∧ (L<w.1 ∨ L<w.2) := by
  unfold offNativeRootForkLongLengths offNativeRootForkTriangle
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem off_thin_empty_old_long_original_membership
    (N d J L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinEmptyOldLongBank N d J L G base ↔
      offThinOriginalMarkTag N d L G base z=.returnOld ∧ longInjectiveCommonCount z=0 ∧
        z.2.1.1.length+z.2.1.2.length≤J ∧ ¬longInjectiveRawRect L z := by
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left hNative]
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hw,hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base true z).mp hz'
    obtain ⟨hL,hR,hK⟩ := off_thin_empty_cell_coords N d a b G z hZ
    obtain ⟨hJ,hOutside⟩ := (off_thin_empty_old_long_lengths_mem J L (a,b)).mp hw
    refine ⟨?_,hK,by simpa only [hL,hR] using hJ,?_⟩
    · rw [←off_thin_native_selected_sector_at_coordinates N d a b 0
        (offThinRectangleCutoff L z) G base z hZ hNative]
      exact (off_thin_return_old_cutoff_iff N d a b 0 (a+b+1) (offThinRectangleCutoff L z)
        G base ⟨z,hZ⟩).mp hTag
    · intro H
      have hA : a≤L ∧ b≤L := by simpa [longInjectiveRawRect,hL,hR,hK] using H
      exact hOutside.elim (fun h=>not_lt_of_ge hA.1 h) (fun h=>not_lt_of_ge hA.2 h)
  · rintro ⟨hTag,hK,hJ,hR⟩
    let a := z.2.1.1.length
    let b := z.2.1.2.length
    have hZ : z∈degreeGateNativeMarkedSector N d a b 0 G := by simpa only [hK,a,b] using hNative
    have hOutside : L<a ∨ L<b := by
      simpa only [longInjectiveRawRect,hK,Nat.sub_zero,not_and_or,not_le] using hR
    have hTag' := (off_thin_native_selected_sector_at_coordinates N d a b 0
      (offThinRectangleCutoff L z) G base z hZ hNative).trans hTag
    have hTag'' := (off_thin_return_old_cutoff_iff N d a b 0 (offThinRectangleCutoff L z)
      (a+b+1) G base ⟨z,hZ⟩).mp hTag'
    exact Finset.mem_biUnion.mpr ⟨(a,b),(off_thin_empty_old_long_lengths_mem J L (a,b)).mpr
      ⟨hJ,hOutside⟩,(off_thin_empty_cell_mem N d a b G base true z).mpr ⟨hZ,hTag''⟩⟩

theorem off_thin_empty_old_long_score_exact (N d J L : ℕ) (G : Graph) (base : Offer) :
    offThinEmptyOldLongScore N d J L G base=∫ b in (0:ℝ)..1,(1-b)*
      ((∑ z∈offThinEmptyOldLongBank N d J L G base,
        offShortReleaseActualGradient N base G z.1*degreeGateNativeMarkedCoefficient N d G 1 b z)/
        ((liveProposals (physicalCompleteOffers N) G).card:ℝ)) := by
  unfold offThinEmptyOldLongScore
  apply off_thin_original_symmetric_sector_score N d G base
  · intro z hz
    obtain ⟨⟨a,b⟩,_,hCell⟩ := Finset.mem_biUnion.mp hz
    exact ⟨a,b,0,((off_thin_empty_cell_mem N d a b G base true z).mp hCell).choose⟩
  · intro z hz
    obtain ⟨⟨a,b⟩,hw,hCell⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hL,hR⟩ := (off_thin_empty_old_long_lengths_mem J L (a,b)).mp hw
    obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base true z).mp hCell
    have hZ' := off_native_swap_cell_mem N d a b 0 G z hZ
    have hTag' := off_thin_native_selected_equal_focus_reverse N d a b 0 (a+b+1) G base z hZ (Or.inl hTag)
    refine Finset.mem_biUnion.mpr ⟨(b,a),(off_thin_empty_old_long_lengths_mem J L (b,a)).mpr
      ⟨by dsimp at *; omega,hR.elim Or.inr Or.inl⟩,(off_thin_empty_cell_mem N d b a G base true _).mpr ⟨hZ',?_⟩⟩
    rw [Nat.add_comm b a]
    exact hTag'.trans hTag

private theorem off_thin_empty_mass_exact (h : ℝ) (hh : 0<h) (a b : ℕ) :
    |offNativeSignedArm (degreeGateNormHorizon h) a*offNativeSignedArm (degreeGateNormHorizon h) b|=
      h^(a+b)*degreeGateForkMass h a b 0 1 := by
  rw [degreeGateForkMass,pow_add,show h^a*h^b*(degreeGateChainMass h a 1*degreeGateChainMass h b 1)=
    (h^a*degreeGateChainMass h a 1)*(h^b*degreeGateChainMass h b 1) by ring,
    degree_gate_chain_normalized_one h hh a,degree_gate_chain_normalized_one h hh b]
  have hs := (degree_gate_normal_horizon_pos h hh).le
  unfold offNativeSignedArm
  simp only [abs_mul,abs_div,abs_pow,abs_neg,abs_of_nonneg hs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]


/-- Absolute value of the actual signed long old-tip sector at one
host. Positivity of intermediate atom prices permits the coarser
coefficient bound without a signed cancellation for the old marks. -/
theorem off_thin_empty_old_long_host_abs_price
    (N i d J L : ℕ) (G : Graph) (base : Offer)
    (K : ℝ) (hK : 0≤K) (hh : 0<sharedBFLD N i) (hp : 0<sharedBFLp N i) (hN : 0<N) :
    let h := sharedBFLD N i
    let d₀ := (N:ℝ)*sharedBFLp N i
    let Q := degreeGateModelQ h 1
    let M := 4*((J+1:ℕ):ℝ)/d₀
    let R := offNativeRootForkLongLengths J L
    let T := liveProposals (physicalCompleteOffers N) G
    (∀ e∈G.toFinset,|offShortReleaseActualGradient N base G e|≤K) →
    (∀ e∈G.toFinset,∀ w∈R,
      (((offThinEmptyCell N d w.1 w.2 G base true).filter (fun z=>z.1=e)).card:ℝ)≤
        M*h^(w.1+w.2)) →
    (∀ dial∈Icc (0:ℝ) 1,∀ w∈R,∀ z∈offThinEmptyCell N d w.1 w.2 G base true,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
        (4*Q)*degreeGateForkMass h w.1 w.2 0 1) →
    |offThinEmptyOldLongScore N d J L G base|≤
      (G.toFinset.card:ℝ)*K*Q*(6*h/d₀)*offThinEmptyOldClockCharge J h/(2*T.card) := by
  intro h d₀ Q M R T hGrad hCount hCoef
  let S := degreeGateNormHorizon h
  let E := G.toFinset
  let A (w : (ℕ×ℕ)) := offThinEmptyCell N d w.1 w.2 G base true
  let Kroot := 4*Q*M
  let P := (E.card:ℝ)*K*Kroot*Real.exp (2*S)/(T.card:ℝ)
  let F (b : ℝ) := (∑ z∈offThinEmptyOldLongBank N d J L G base,offShortReleaseActualGradient N base G z.1*
    degreeGateNativeMarkedCoefficient N d G 1 b z)/(T.card:ℝ)
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast hN) hp
  have hM : 0≤M := by unfold M; positivity
  have hKR : 0≤Kroot := by unfold Kroot; positivity
  have hRoots (w : (ℕ×ℕ)) (z : DegreeGateHostMarkedObject) (hz : z∈A w) : z.1∈E := by
    obtain ⟨hn,_⟩ := (off_thin_empty_cell_mem N d w.1 w.2 G base true z).mp hz
    exact (off_thin_native_cell_live_keys N d _ _ _ G z hn).1
  have hNative (b : ℝ) (hb : b∈Icc (0:ℝ) 1) (w : (ℕ×ℕ)) (hw : w∈R)
      (e : Edge) (he : e∈E) :
      ∑ z∈(A w).filter (fun z=>z.1=e),|degreeGateNativeMarkedCoefficient N d G 1 b z|≤
        Kroot* |offNativeSignedArm S w.1*offNativeSignedArm S w.2| := by
    let C₀ := (A w).filter (fun z=>z.1=e)
    let V := degreeGateForkMass h w.1 w.2 0 1
    have hV : 0≤V := degree_gate_fork_mass_pos h hh _ _ _
    have hT : |offNativeSignedArm S w.1*offNativeSignedArm S w.2|=h^(w.1+w.2)*V :=
      off_thin_empty_mass_exact h hh w.1 w.2
    calc
      _ ≤ ∑ _z∈C₀,(4*Q)*V := Finset.sum_le_sum (fun z hz=>
        hCoef b hb w hw z (Finset.mem_filter.mp hz).1)
      _ = (C₀.card:ℝ)*((4*Q)*V) := by simp [nsmul_eq_mul]
      _ ≤ (M*h^(w.1+w.2))*((4*Q)*V) :=
        mul_le_mul_of_nonneg_right (hCount e he w hw) (by positivity)
      _ = _ := by rw [hT]; unfold Kroot; ring
  have hBound (b : ℝ) (hb : b∈Icc (0:ℝ) 1) : |F b|≤P := by
    let c (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 b z|
    let zPrice (z : DegreeGateHostMarkedObject) := |offShortReleaseActualGradient N base G z.1| *c z
    unfold F P
    rw [abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (degree_gate_sum_biUnion_bound R A zPrice (fun _=>by unfold zPrice c; positivity)).trans ?_
    have hEach (w : (ℕ×ℕ)) (hw : w∈R) :
        (∑ z∈A w,zPrice z)≤(E.card:ℝ)*K*Kroot* |offNativeSignedArm S w.1*offNativeSignedArm S w.2| := by
      rw [←Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1) (hRoots w)]
      have hE (e : Edge) (he : e∈E) :
          (∑ z∈(A w).filter (fun z=>z.1=e),zPrice z)≤K*(Kroot* |offNativeSignedArm S w.1*offNativeSignedArm S w.2|) := by
        calc
          _ ≤ ∑ z∈(A w).filter (fun z=>z.1=e),K*c z := by
            apply Finset.sum_le_sum
            intro z hz
            unfold zPrice
            rw [(Finset.mem_filter.mp hz).2]
            exact mul_le_mul_of_nonneg_right (hGrad e he) (abs_nonneg _)
          _ = K*(∑ z∈(A w).filter (fun z=>z.1=e),c z) := by rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hNative b hb w hw e he) hK
      calc
        _ ≤ ∑ _e∈E,K*(Kroot* |offNativeSignedArm S w.1*offNativeSignedArm S w.2|) := Finset.sum_le_sum hE
        _ = _ := by simp [nsmul_eq_mul]; ring
    refine (Finset.sum_le_sum hEach).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (off_long_root_unsigned_clock_envelope J L S hS) (by positivity)
  have hCont : Continuous F := by
    unfold F
    exact (continuous_finsetSum _ (fun z _=>continuous_const.mul
      (longInjective_native_mark_dial_continuous N d G 1 z))).div_const _
  rw [off_thin_empty_old_long_score_exact N d J L G base]
  change |∫ b in (0:ℝ)..1,(1-b)*F b|≤_
  refine (off_thin_integrated_signed_abs_half F hCont P hBound).trans_eq ?_
  unfold P Kroot M offThinEmptyOldClockCharge
  rw [div_div,mul_comm (T.card:ℝ) (2:ℝ)]
  congr 1
  dsimp [S, E]
  have hne : h ≠ 0 := hh.ne'
  field_simp [hne,hd₀.ne']
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
