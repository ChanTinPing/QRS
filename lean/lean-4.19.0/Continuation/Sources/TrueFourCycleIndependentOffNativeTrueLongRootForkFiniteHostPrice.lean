module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkLiveFibreSum
public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedSignedSum
public import TrueFourCycleIndependentOffNativeTrueLongRootForkJointAcceptedGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual complete fixed-host sum, before the shared live denominator.
The only absolute count taken before the length sum is the explicit
calibration debt. The signed homogeneous term is taken after the
rectangle sum and after keeping the physical root weight. -/
theorem off_long_root_finite_host_price
    (N J L depth : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (base : Offer) (dial h Q C U E η : ℝ) (hh : 0<h)
    (hQ : 0≤Q) (hC : 0≤C) (hU : 0≤U) (hE : 0≤E) (hη : 0≤η)
    (hJL : 2*L≤J)
    (μ : (ℕ×ℕ)→ℝ) (grad : Edge→ℝ) :
    let R := offLongRootLiveDirections N G
    let P := offNativeRootForkLongLengths J L
    let S := Real.log (1+2*h)/2
    let W := fun p : ℕ×ℕ=>offNativeSignedArm S p.1*offNativeSignedArm S p.2
    let A := fun p : ℕ×ℕ=>offNativeTrueLongRootForkRoster N depth L p.1 p.2 G base
    (∀ xs∈R,|grad (edge xs.1 xs.2)|≤C ∧ 0≤μ xs ∧ μ xs≤U) →
    (∀ e∈G.toFinset,|grad e|≤C) →
    (∀ p∈P,(L<p.1∨L<p.2) ∧ 2≤p.1+p.2 ∧ p.1<depth ∧ p.2<depth) →
    (∀ xs∈R,∀ p∈P,
      |((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)/h^(p.1+p.2)-μ xs|≤E*μ xs) →
    (∀ p∈P,∀ z∈A p,
      |degreeGateNativeMarkedCoefficient N depth G 1 dial z-
        (-1:ℝ)^(p.1+p.2)*(Q*degreeGateForkMass h p.1 p.2 0 1)|≤
          η*(Q*degreeGateForkMass h p.1 p.2 0 1)) →
    |∑ p∈P,∑ z∈A p,grad z.1*degreeGateNativeMarkedCoefficient N depth G 1 dial z| ≤
      (R.card:ℝ)*C*Q*U *
        (|(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-
           (offNativeSignedShortArmPoly L S)^2| + (E+η*(1+E))*(∑ p∈P,|W p|)) := by
  intro R P S W A hRoot hGrad hLen hCount hPrice
  let n (p xs : ℕ×ℕ) := ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)/h^(p.1+p.2)
  let V (p : ℕ×ℕ) := Q*degreeGateForkMass h p.1 p.2 0 1
  let c (p : ℕ×ℕ) := (-1:ℝ)^(p.1+p.2)*V p
  let Z (p : ℕ×ℕ) := ∑ z∈A p,grad z.1*degreeGateNativeMarkedCoefficient N depth G 1 dial z
  let B (p : ℕ×ℕ) := ∑ xs∈R, grad (edge xs.1 xs.2)*(Q*W p*n p xs)
  let T := (∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2
  let D := (R.card:ℝ)*C*Q*U
  have hD : 0≤D := by unfold D; positivity
  have hV (p) : 0≤V p := by
    unfold V
    rw [degreeGateForkMass,degree_gate_chain_mass_closed h hh _ _ (by norm_num),
      degree_gate_chain_mass_closed h hh _ _ (by norm_num)]
    unfold degreeGatePriorityPrimitive
    have hx : 0≤Real.log (1+2*h*1) := Real.log_nonneg (by linarith)
    positivity
  have hScale (p : ℕ×ℕ) : h^(p.1+p.2)*c p = Q*W p := by
    have H := off_native_true_root_fork_mass_scaled h hh p.1 p.2
    unfold c V W S
    linear_combination Q*H
  have hCell (p xs : ℕ×ℕ) :
      c p*((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)=Q*W p*n p xs := by
    rw [←hScale]
    unfold n
    field_simp [hh.ne']
    ring
  have hCellAbs (p xs : ℕ×ℕ) :
      V p*((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)=Q*|W p| * n p xs := by
    have H := congrArg abs (hCell p xs)
    simp only [abs_mul,c,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (hV p),
      abs_of_nonneg hQ] at H
    have hn : 0≤n p xs := by unfold n; positivity
    simpa only [Nat.abs_cast,abs_of_nonneg hn] using H
  have hNC (p) (hp : p∈P) xs (hxs : xs∈R) : n p xs≤(1+E)*U := by
    have he := (abs_le.mp (hCount xs hxs p hp)).2
    have hμ := (hRoot xs hxs).2.2
    change n p xs-μ xs≤E*μ xs at he
    linarith only [he,mul_le_mul_of_nonneg_left hμ hE,hμ]
  have hDiff (p) (hp : p∈P) : |Z p-B p|≤D*(η*(1+E))*|W p| := by
    obtain ⟨hL,hMin,hL',hR'⟩ := hLen p hp
    have hCellBound := off_long_root_wheel_weighted_coefficient N depth L p.1 p.2 G base hG
      hL hMin hL' hR' dial (V p) η C hC (hV p) hη grad hGrad (hPrice p hp)
    rw [off_long_root_wheel_live_direction_sum,off_long_root_wheel_live_direction_card_eq] at hCellBound
    have hMain : c p*(∑ xs∈R,grad (edge xs.1 xs.2)*
        ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ))=B p := by
      unfold B
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro xs _
      rw [mul_left_comm (c p), hCell]
    change |Z p-(c p)* _|≤_ at hCellBound
    rw [hMain] at hCellBound
    refine hCellBound.trans ?_
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _xs∈R,(C*η)*(Q*|W p| * ((1+E)*U)) := by
        apply sum_le_sum
        intro xs hxs
        rw [show ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)*(C*η*V p)=
          (C*η)*(V p*((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ)) by ring,hCellAbs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNC p hp xs hxs) (by positivity)) (by positivity)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; unfold D; ring
  have hHom : |∑ p∈P,B p|≤D*(|T|+E*(∑ p∈P,|W p|)) := by
    unfold B
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _xs∈R,C*(Q*U*(|T|+E*(∑ p∈P,|W p|))) := by
        apply sum_le_sum
        intro xs hxs
        rw [←Finset.mul_sum,abs_mul]
        apply mul_le_mul (hRoot xs hxs).1 _ (abs_nonneg _) hC
        have e := off_long_root_actual_one_fibre_signed_sum N J L xs.1 xs.2 G h Q (μ xs) E hh hQ
          hJL (hCount xs hxs)
        have hEq : (∑ p∈P,Q*W p*n p xs) =
            ∑ p∈P,Q*((-1:ℝ)^(p.1+p.2)*degreeGateForkMass h p.1 p.2 0 1)*
            ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ) := by
          apply sum_congr rfl
          intro p _
          simpa [c,V,mul_assoc,mul_left_comm,mul_comm] using (hCell p xs).symm
        rw [hEq]
        have hA : |(∑ p∈P,Q*((-1:ℝ)^(p.1+p.2)*degreeGateForkMass h p.1 p.2 0 1)*
            ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ))| ≤
            (∑ p∈P,Q*(E*μ xs)*|W p|)+|Q*μ xs*T| := by
          have H := abs_add_le ((∑ p∈P,Q*((-1:ℝ)^(p.1+p.2)*degreeGateForkMass h p.1 p.2 0 1)*
            ((offLongRootOrientedFibre N p.1 p.2 G xs.1 xs.2).card:ℝ))-Q*μ xs*T) (Q*μ xs*T)
          rw [sub_add_cancel] at H
          exact H.trans (add_le_add_right e _)
        refine hA.trans ?_
        rw [←Finset.mul_sum,abs_mul,abs_of_nonneg (mul_nonneg hQ (hRoot xs hxs).2.1)]
        have hμ := (hRoot xs hxs).2.2
        calc
          _ = Q*μ xs*(|T|+E*(∑ p∈P,|W p|)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ hQ) (by positivity)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; unfold D; ring
  change |∑ p∈P,Z p|≤D*(|T|+(E+η*(1+E))*(∑ p∈P,|W p|))
  rw [show (∑ p∈P,Z p)=(∑ p∈P,(Z p-B p))+(∑ p∈P,B p) by
     rw [Finset.sum_sub_distrib,sub_add_cancel] ]
  refine (abs_add_le _ _).trans ?_
  have hErr := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hDiff)
  rw [←Finset.mul_sum] at hErr
  exact (add_le_add hErr hHom).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
