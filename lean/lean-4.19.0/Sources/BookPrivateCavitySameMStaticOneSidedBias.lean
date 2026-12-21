module

public import BookPrivateCavitySameMStaticPhysicalSeparation
public import BookPrivateCavitySameMStaticTrueDegreePhysicalBias
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Finset JSP960.CodegreeMomentAssembly
open scoped Topology
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_C4_signed_bridge (A : V→V→Bool) (hs : 0<physicalC4BridgeScale A) :
    physicalCenteredC4Ratio A*physicalC4BridgeScale A =
      physicalFullColor A-physicalC4BridgeBias A := by
  have hc : centeredC4Capacity A≠0 := by
    intro h
    simp [physicalC4BridgeScale,h] at hs
  unfold physicalCenteredC4Ratio physicalC4BridgeScale physicalC4BridgeBias
  field_simp [hc]
  ring

def c4LowerBiasBad (A : V→V→Bool) : Bool :=
  decide (physicalC4BridgeBias A < -physicalC4BridgeScale A/4)

theorem physical_C4_true_forces_color_or_negative_bias (A : V→V→Bool)
    (ht : |physicalCenteredC4Ratio A-8/3|<1/4) (hc : c4StaticWindowBad A=false) :
    c4LowerBiasBad A=true := by
  have h := (show 0<physicalC4BridgeScale A ∧
    |physicalFullColor A-2*physicalC4BridgeScale A|<physicalC4BridgeScale A/8 from
    by simpa [c4StaticWindowBad] using hc)
  have ht' : (29:ℝ)/12 < physicalCenteredC4Ratio A := by linarith [(abs_lt.mp ht).1]
  have hh := physical_C4_signed_bridge A h.1
  have hl := mul_lt_mul_of_pos_right ht' h.1
  simp only [c4LowerBiasBad,decide_eq_true_eq]
  linarith [(abs_lt.mp h.2).2]

/-- Color agreement need only hold on overlap. The opposing signed tail
can be paid under either marginal, or directly under the overlap. -/
theorem static_physical_sameM_separation_one_sided
    {X V : ℕ→Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]
    [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)]
    (P Q : ∀ n,OutcomeLaw (X n)) (A : ∀ n,X n→V n→V n→Bool)
    (hTrue : Tendsto (fun n=>prob (P n) (within (fun x=>physicalCenteredC4Ratio (A n x))
      (8/3) (1/4))) atTop (𝓝 1))
    (hColor : Tendsto (fun n=>overlapProb (P n) (Q n) (fun x=>c4StaticWindowBad (A n x))) atTop (𝓝 0))
    (hBias : Tendsto (fun n=>overlapProb (P n) (Q n) (fun x=>c4LowerBiasBad (A n x))) atTop (𝓝 0)) :
    Tendsto (fun n=>finiteTV (P n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_TV_one_of_overlap_event P Q (fun n => within (fun x=>physicalCenteredC4Ratio (A n x))
    (8/3) (1/4)) hTrue
  have h := hColor.add hBias
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n=>overlap_nonneg _ _ _
  · apply Eventually.of_forall
    intro n
    unfold overlapProb
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _))
    cases ht : within (X:=X) (n:=n) (fun x=>physicalCenteredC4Ratio (A n x)) (8/3) (1/4) x
    · cases hc : c4StaticWindowBad (A n x) <;> cases hb : c4LowerBiasBad (A n x) <;> simp [bit,hc,hb]
    · cases hc : c4StaticWindowBad (A n x)
      · have ht' : |physicalCenteredC4Ratio (A n x)-8/3|<1/4 := by simpa [within] using ht
        have hb := physical_C4_true_forces_color_or_negative_bias _ ht' hc
        simp [bit,hc,hb]
      · cases hb : c4LowerBiasBad (A n x) <;> simp [bit,hc,hb]

/-- The exact two tails need only be controlled in their harmful directions.
The energy appears only in a lower-order linear cost. -/
theorem c4_lower_bias_of_signed_degree_bounds (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 2≤Fintype.card V) (K b c : ℝ)
    (h : let p := observedDensity A
      let D := ((Fintype.card V:ℝ)-1)*p
      1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ 0≤D-4*p+1 ∧
      -b≤degreeQuad A D ∧ degreeRemainder A D≤c) :
    let n : ℝ := Fintype.card V
    let p := observedDensity A
    let D := (n-1)*p
    (-(D-4*p+1)*b-c-(D+5*K+23)*DegreeEnergy.degreeEnergy A-n*(K+30)*D^2) ≤
      physicalC4BridgeBias A := by
  let n : ℝ := Fintype.card V
  let p := observedDensity A
  let D := (n-1)*p
  let U := DegreeEnergy.degreeEnergy A
  obtain ⟨hD,hp,hp1,hK,hCoef,hQ,hR⟩ := h
  have hU : 0≤U := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hb := physical_color_C4_exact_cancellation A hZ hS hT hn
  change physicalC4BridgeBias A = c4StaticBias n p D U
    (degreeQuad A D) (degreeRemainder A D) at hb
  have hrem := neg_le_of_abs_le (c4StaticBias_abs_bound n p D U 0 0 K
      (by positivity) hD hp hp1 hK hU)
  simp only [abs_zero,mul_zero,zero_add] at hrem
  have hlin := mul_le_mul_of_nonneg_left hQ hCoef
  change (D-4*p+1)*(-b) ≤ (D-4*p+1)*degreeQuad A D at hlin
  change degreeRemainder A D ≤ c at hR
  have hEq : physicalC4BridgeBias A=(D-4*p+1)*degreeQuad A D-
      degreeRemainder A D+c4StaticBias n p D U 0 0 := by
    rw [hb]
    unfold c4StaticBias
    ring
  change -(D-4*p+1)*b-c-(D+5*K+23)*U-n*(K+30)*D^2≤physicalC4BridgeBias A
  nlinarith only [hrem,hlin,hR,hEq]

#print axioms static_physical_sameM_separation_one_sided
#print axioms c4_lower_bias_of_signed_degree_bounds
end
end JSP960.BookPrivateCavity.SameM
