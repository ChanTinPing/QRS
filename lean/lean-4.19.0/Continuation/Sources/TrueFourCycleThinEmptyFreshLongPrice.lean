module

public import TrueFourCycleThinEmptyFreshLongCount
public import TrueFourCycleThinEmptyOldLongPrice
public import TrueFourCycleIndependentOffNativeTrueLongRootForkClockEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinEmptyFreshLongBank (N d J L : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  (offNativeRootForkLongLengths J L).biUnion fun w=>offThinEmptyCell N d w.1 w.2 G base false

def offThinEmptyFreshLongScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (z∈offThinEmptyFreshLongBank N d J L G base)) true

theorem off_thin_empty_fresh_long_score_exact (N d J L : ℕ) (G : Graph) (base : Offer) :
    offThinEmptyFreshLongScore N d J L G base=∫ b in (0:ℝ)..1,(1-b)*
      ((∑ z∈offThinEmptyFreshLongBank N d J L G base,
        offShortReleaseActualGradient N base G z.1*degreeGateNativeMarkedCoefficient N d G 1 b z)/
        ((liveProposals (physicalCompleteOffers N) G).card:ℝ)) := by
  unfold offThinEmptyFreshLongScore
  apply off_thin_original_symmetric_sector_score N d G base
  · intro z hz
    obtain ⟨⟨a,b⟩,_,hCell⟩ := Finset.mem_biUnion.mp hz
    exact ⟨a,b,0,((off_thin_empty_cell_mem N d a b G base false z).mp hCell).choose⟩
  · intro z hz
    obtain ⟨⟨a,b⟩,hw,hCell⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hL,hR⟩ := (off_thin_empty_old_long_lengths_mem J L (a,b)).mp hw
    obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base false z).mp hCell
    have hZ' := off_native_swap_cell_mem N d a b 0 G z hZ
    have hTag' := off_thin_native_selected_equal_focus_reverse N d a b 0 (a+b+1) G base z hZ (Or.inr (Or.inl hTag))
    refine Finset.mem_biUnion.mpr ⟨(b,a),(off_thin_empty_old_long_lengths_mem J L (b,a)).mpr
      ⟨by dsimp at *; omega,hR.elim Or.inr Or.inl⟩,(off_thin_empty_cell_mem N d b a G base false _).mpr ⟨hZ',?_⟩⟩
    rw [Nat.add_comm b a]
    exact hTag'.trans hTag

private theorem off_thin_empty_finite_coeff_sum_relative {X : Type*} (A : Finset X)
    (v : X→ℝ) (c W M η ε : ℝ)
    (hW : 0≤W) (_hM : 0≤M) (hη : 0≤η) (_hε : 0≤ε) (hc : |c|=W)
    (hCount : |(A.card:ℝ)-M|≤ε*M)
    (hCoef : ∀ x∈A,|v x-c|≤η*W) :
    |(∑ x∈A,v x)-M*c|≤(ε+η*(1+ε))*M*W := by
  have hCard : (A.card:ℝ)≤(1+ε)*M := by
    have H := (le_abs_self ((A.card:ℝ)-M)).trans hCount
    linarith
  have hFinite : |(∑ x∈A,v x)-(A.card:ℝ)*c|≤(A.card:ℝ)*(η*W) := by
    have hConst (u : ℝ) : (∑ _x∈A,u) = (A.card:ℝ)*u := by
      simp [Finset.sum_const,nsmul_eq_mul]
    rw [←hConst c,←Finset.sum_sub_distrib,←hConst (η*W)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hCoef)
  have hLeading : |(A.card:ℝ)*c-M*c|≤ε*M*W := by
    rw [←sub_mul,abs_mul,hc]
    exact mul_le_mul_of_nonneg_right hCount hW
  calc
    _ ≤ |(∑ x∈A,v x)-(A.card:ℝ)*c| + |(A.card:ℝ)*c-M*c| := by
      convert abs_add_le ((∑ x∈A,v x)-(A.card:ℝ)*c) ((A.card:ℝ)*c-M*c) using 1
      ring
    _ ≤ ((1+ε)*M)*(η*W)+ε*M*W := by
      exact add_le_add (hFinite.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg hη hW))) hLeading
    _ = _ := by ring


/-- Genuine zero-common native cancellation at one root. Absolute
coefficient errors are separated before summing the exact signed
rectangle and the offered type remains fixed in each coefficient. -/
theorem off_thin_empty_fresh_long_root_price
    (N i d L : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hReady : offThinAtomCleanCoeffReady N i G d)
    (dial : ℝ) (hDial : dial∈Icc (0:ℝ) 1) (μ E : ℝ) (hμ : 0≤μ) (hE : 0≤E)
    (hh : 0<sharedBFLD N i) (hδ : 0≤longInjectiveDelta N i) (hJL : 2*L≤longInjectiveMiddleLogCut N 10) :
    let J := longInjectiveMiddleLogCut N 10
    let h := sharedBFLD N i
    let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
    let Q := degreeGateModelQ h 1
    let S := degreeGateNormHorizon h
    let R := offNativeRootForkLongLengths J L
    let W (p : ℕ×ℕ) := offNativeSignedArm S p.1*offNativeSignedArm S p.2
    let A (p : ℕ×ℕ) := (offThinEmptyCell N d p.1 p.2 G base false).filter (fun z=>z.1=e)
    (∀ p∈R,|((A p).card:ℝ)-μ*h^(p.1+p.2)|≤(3*E)*(μ*h^(p.1+p.2))) →
    |∑ p∈R,∑ z∈A p,degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
      (Q*μ*3)*(|(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2|+
        (E+η*(1+E))*(∑ p∈R,|W p|)) := by
  intro J h η Q S R W A hCount
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hη : 0≤η := by unfold η; positivity
  let v := degreeGateNativeMarkedCoefficient N d G 1 dial
  let δ := 3*E+η*(1+3*E)
  have hCell (p : ℕ×ℕ) (hp : p∈R) : |(∑ z∈A p,v z)-Q*μ*W p|≤(Q*μ*δ)* |W p| := by
    let F := degreeGateForkMass h p.1 p.2 0 1
    let M := μ*h^(p.1+p.2)
    let c := (-1:ℝ)^(p.1+p.2)*(Q*F)
    have hF : 0≤F := degree_gate_fork_mass_pos h hh _ _ _
    have hc : |c|=Q*F := by
      unfold c
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (mul_nonneg hQ hF)]
    have hCoef (z : DegreeGateHostMarkedObject) (hz : z∈A p) : |v z-c|≤η*(Q*F) := by
      obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d p.1 p.2 G base false z).mp (Finset.mem_filter.mp hz).1
      have hc := off_thin_native_fresh_return_atom_clean N d p.1 p.2 0 (p.1+p.2+1) G base z hZ (Or.inl hTag)
      have hJ' : p.1+p.2≤J := ((off_thin_empty_old_long_lengths_mem J L p).mp hp).1
      simpa only [Nat.sub_zero] using hReady dial hDial p.1 p.2 0 (Nat.zero_le _) (Nat.zero_le _)
        (by simpa only [Nat.sub_zero] using hJ') z hZ hc
    have hErr := off_thin_empty_finite_coeff_sum_relative (A p) v c (Q*F) M η (3*E)
      (mul_nonneg hQ hF) (by unfold M; positivity) hη (by positivity) hc (hCount p hp) hCoef
    have hLead : M*c=Q*μ*W p := by
      calc
        _ = Q*μ*(h^(p.1+p.2)*((-1:ℝ)^(p.1+p.2)*F)) := by unfold M c; ring
        _ = _ := by
          unfold F W
          rw [off_native_true_root_fork_mass_scaled h hh p.1 p.2]
          rfl
    have hAbs : M*(Q*F)=Q*μ* |W p| := by
      have hm : 0≤M := by unfold M; positivity
      have H := congrArg abs hLead
      rw [abs_mul,abs_of_nonneg hm,hc,abs_mul,abs_of_nonneg (mul_nonneg hQ hμ)] at H
      exact H
    rw [hLead] at hErr
    calc
      _ ≤ δ*M*(Q*F) := hErr
      _ = _ := by rw [mul_assoc,hAbs]; ring
  have hDelta : |(∑ p∈R,∑ z∈A p,v z)-Q*μ*(∑ p∈R,W p)|≤Q*μ*δ*(∑ p∈R,|W p|) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hCell)
  have hMain : (∑ p∈R,W p)=(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-
      (offNativeSignedShortArmPoly L S)^2 := by
    unfold R W
    rw [off_native_root_signed_rectangle_exact J L hJL S,off_native_root_signed_triangle_poly]
  let B := |(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2|
  let U := ∑ p∈R,|W p|
  have hD : δ≤3*(E+η*(1+E)) := by unfold δ; nlinarith only [hη]
  have hTr := abs_add_le ((∑ p∈R,∑ z∈A p,v z)-Q*μ*(∑ p∈R,W p)) (Q*μ*(∑ p∈R,W p))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (mul_nonneg hQ hμ),hMain] at hTr
  rw [hMain] at hDelta
  change |∑ p∈R,∑ z∈A p,v z|≤Q*μ*3*(B+(E+η*(1+E))*U)
  have hUpper := hTr.trans (add_le_add_right hDelta _)
  change _≤Q*μ*δ*U+Q*μ*B at hUpper
  refine hUpper.trans ?_
  have hErr := mul_le_mul_of_nonneg_left hD (by unfold U; positivity : 0≤Q*μ*U)
  have hB : 0≤Q*μ*B := by unfold B; positivity
  nlinarith only [hErr,hB]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
