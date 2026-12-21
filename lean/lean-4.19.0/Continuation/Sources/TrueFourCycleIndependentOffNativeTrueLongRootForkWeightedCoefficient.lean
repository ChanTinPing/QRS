module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkWeightedReadback
public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCoeff
public import TrueFourCycleIndependentOffNativeTrueLongRootForkMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

def offLongRootWheelEdge (N l r : ℕ) (q : OffLongRootWheel N l r) : Edge :=
  edge (q 0).val (q ⟨l+1,by omega⟩).val

theorem off_long_root_wheel_edge_match
    (N l r : ℕ) (G : Graph) (w : DegreeGateHostMarkedObject) (q : OffLongRootWheel N l r)
    (h : offLongRootWheelMatches N l r G w q) :
    offLongRootWheelEdge N l r q=w.1 := by
  obtain ⟨x,s,y,z,A,B,hg,he,_,_,_⟩ := h
  have h0 := congrArg (fun W : List ℕ => W[0]?) hg.1
  have hx : (q 0).val=x := by simpa using h0
  have hS := congrArg (fun W : List ℕ => W[l+1]?) hg.1
  have hT : l < (s::A).reverse.length := by simp [hg.2.1]
  have hL : (s::A).reverse[l]?=some s := by
    have hEq : (s::A).reverse=A.reverse++[s] := by simp
    rw [hEq]
    simp [List.getElem?_append_right,hg.2.1]
  have hs : (q ⟨l+1,by omega⟩).val=s := by
    have hi : l+1 < 1+l+r+1 := by omega
    change (List.ofFn (fun i => (q i).val))[l+1]? =
      (x::offShortRootForkRim s A B)[l+1]? at hS
    rw [List.getElem?_ofFn,dif_pos hi,List.getElem?_cons_succ,offShortRootForkRim,
      List.getElem?_append_left hT,hL] at hS
    exact Option.some.inj hS
  rw [offLongRootWheelEdge,hx,hs,he]

/-- At each fixed dial the homogeneous comparison uses exactly the
native clock mass. Only the remainder uses unsigned prices. -/
theorem off_long_root_wheel_weighted_coefficient
    (N d L l r : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (hLong : L<l∨L<r) (hMin : 2≤l+r) (hLd : l<d) (hRd : r<d)
    (a V eta C : ℝ) (hC : 0≤C) (_hV : 0≤V) (_hEta : 0≤eta)
    (grad : Edge→ℝ)
    (hGrad : ∀ e∈G.toFinset,|grad e|≤C)
    (hPrice : ∀ z∈offNativeTrueLongRootForkRoster N d L l r G base,
      |degreeGateNativeMarkedCoefficient N d G 1 a z - (-1:ℝ)^(l+r)*V|≤eta*V) :
    |(∑ z∈offNativeTrueLongRootForkRoster N d L l r G base,
      grad z.1*degreeGateNativeMarkedCoefficient N d G 1 a z) -
      (((-1:ℝ)^(l+r)*V)*(∑ q∈offLongRootWheelRoster N l r G,grad (offLongRootWheelEdge N l r q)))| ≤
       (offLongRootWheelRoster N l r G).card*(C*eta*V) := by
  let R := offNativeTrueLongRootForkRoster N d L l r G base
  let Q := offLongRootWheelRoster N l r G
  let c := (-1:ℝ)^(l+r)*V
  have hGradSum : (∑ z∈R,grad z.1)=∑ q∈Q,grad (offLongRootWheelEdge N l r q) :=
    off_long_root_wheel_weighted_exact N d L l r G base hG hLong hMin hLd hRd _ _
      (fun z _ q _ h => congrArg grad (off_long_root_wheel_edge_match N l r G z q h).symm)
  have hCard : (R.card:ℝ)=Q.card := by
    simpa using off_long_root_wheel_weighted_exact N d L l r G base hG hLong hMin hLd hRd
      (fun _=> (1:ℝ)) (fun _=>1) (by intros; rfl)
  change |(∑ z∈R, grad z.1*degreeGateNativeMarkedCoefficient N d G 1 a z) -
    c*(∑ q∈Q,grad (offLongRootWheelEdge N l r q))|≤(Q.card:ℝ)*(C*eta*V)
  rw [←hGradSum,Finset.mul_sum,←Finset.sum_sub_distrib,←hCard]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro z hz
  have hz' : z∈offShortTrueRootForkRoster N d (max l r) l r G base := by
    simpa only [R,offNativeTrueLongRootForkRoster,if_pos hLong,offNativeTrueRootForkAnyLength] using hz
  have hg := hGrad z.1 (off_short_true_root_fork_roster_literal N d (max l r) l r G base z hz').1
  rw [show grad z.1*degreeGateNativeMarkedCoefficient N d G 1 a z-c*grad z.1 =
    grad z.1*(degreeGateNativeMarkedCoefficient N d G 1 a z-c) by ring, abs_mul]
  calc
    _ ≤ C*(eta*V) := mul_le_mul hg (hPrice z hz) (abs_nonneg _) hC
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
