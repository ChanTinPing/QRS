module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoeffMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateNativeWindowAbs (N d J : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ m∈range (J+1), ∑ k∈range (m+1),∑ l∈range (m-k+1),
    degreeGateNativeSectorAbs N d (k+l) (m-l) k G s a

def degreeGateWindowPoly (J : ℕ) : ℝ :=
  ((J:ℝ)+2)^2 + (((J:ℝ)+1)^2*(J:ℝ))*((J:ℝ)+2)^3

theorem degree_gate_fork_mass_pos (h : ℝ) (hh : 0<h) (l r k : ℕ) :
    0≤degreeGateForkMass h l r k 1 := by
  rw [degree_gate_shared_trunk_fork_mass h hh,degree_gate_chain_mass_closed h hh]
  · have hp : 0≤degreeGatePriorityPrimitive h 1 := by
      unfold degreeGatePriorityPrimitive
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    positivity
  · norm_num
  · norm_num

theorem degree_gate_native_window_abs_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ lowerCommonSteps N, ∀ J : ℕ,
      (2+2*(J:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ d q : ℕ, q+J+1≤d →
      ∀ (s h H ζ η : ℝ), s∈Set.Icc 0 1 → 0<h → 0≤H →
      0≤ζ → 0≤η →
      H^2=1+ζ → (L:ℝ)=h*(1+η) →
      degreeGateNormHorizon h*(ζ+η+ζ*η)≤1 →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,t4ActualGood N a i G → DegreeGatePhysicalRowCal N q G b h H) →
      ∀ _base : Offer,
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => degreeGateNativeWindowAbs N d J G s b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        8*Real.exp 4*H*degreeGateModelQ h s*degreeGateWindowPoly J *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2) * (1+2*h)^2 := by
  filter_upwards [degree_gate_native_sector_abs_mean hc hca hcw hcm K] with N hM
  intro i hi J hSize L hL p hp d q hDepth s h H ζ η hs hh hH hζ hη hHZ hLη hSmall b hb hCal base
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G₀ := physicalCompleteGraph N
  let C := 4*H*degreeGateModelQ h s*degreeGateWindowPoly J * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2)
  have hQ : 0 ≤ degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  have hC : 0 ≤ C := by dsimp [C,degreeGateWindowPoly]; positivity
  unfold degreeGateNativeWindowAbs
  rw [guardedHostMean_finite_sum]
  apply le_trans (b:=C*(∑ m∈range (J+1),∑ k∈range (m+1),∑ l∈range (m-k+1),
      ((1+ζ)*(1+η))^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)))
  · simp only [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [guardedHostMean_finite_sum]
    apply sum_le_sum
    intro k hk
    rw [guardedHostMean_finite_sum]
    apply sum_le_sum
    intro l hl
    have hmJ : m≤J := Nat.le_of_lt_succ (mem_range.mp hm)
    have hkM : k≤m := Nat.le_of_lt_succ (mem_range.mp hk)
    have hlM : l≤m-k := Nat.le_of_lt_succ (mem_range.mp hl)
    let u := (k+l)+(m-l-k)
    have hu : u=m := by dsimp [u]; omega
    have hLeft : q+(k+l)+1≤d := by omega
    have hRight : q+(m-l)+1≤d := by omega
    have hS : 2+2*(u:ℝ) ≤ K*(Real.log (N:ℝ))^2 := by
      have hm' : (m:ℝ)≤J := by exact_mod_cast hmJ
      rw [hu]
      linarith
    refine (hM i hi (k+l) (m-l) k (Nat.le_add_right _ _) hS L hL hp d q hLeft hRight s h H
      hs hh hH b hCal base).trans ?_
    change 2*(H^(1+2*u)*degreeGateModelQ h s*degreeGateForkMass h (k+l-k) (m-l-k) k 1) *
      (2^(u+1)*(((u:ℝ)+2)^2+(((k+l+1)*(m-l+1)*u:ℕ):ℝ)*((u:ℝ)+2)^3) *
      ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u)) ≤ _
    rw [hu,Nat.add_sub_cancel_left,show m-l-k=m-k-l by omega]
    have hPoly : ((m:ℝ)+2)^2+(((k+l+1)*(m-l+1)*m:ℕ):ℝ)*((m:ℝ)+2)^3 ≤ degreeGateWindowPoly J := by
      have hM : (m:ℝ)≤J := by exact_mod_cast hmJ
      have hL' : ((k+l+1:ℕ):ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast (show k+l+1≤J+1 by omega)
      have hR' : ((m-l+1:ℕ):ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast (show m-l+1≤J+1 by omega)
      have h1 : (((k+l+1)*(m-l+1)*m:ℕ):ℝ) ≤ ((J:ℝ)+1)^2*(J:ℝ) := by
        push_cast at hL' hR' ⊢
        rw [pow_two]
        exact mul_le_mul (mul_le_mul hL' hR' (by positivity) (by positivity)) hM (by positivity) (by positivity)
      unfold degreeGateWindowPoly
      exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity))
    have hFork := degree_gate_fork_mass_pos h hh l (m-k-l) k
    have hStep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (show 0 ≤ (2:ℝ)^(m+1) by positivity))
        (show 0≤(1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^m by positivity))
      (show 0≤2*(H^(1+2*m)*degreeGateModelQ h s*degreeGateForkMass h l (m-k-l) k 1)
        from mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pow_nonneg hH _) hQ) hFork))
    refine hStep.trans_eq ?_
    dsimp [C]
    rw [pow_add H 1 (2*m),pow_one,pow_mul H 2 m,hHZ,hLη,mul_pow,mul_pow,pow_succ (2:ℝ)]
    ring
  · have H0 := degree_gate_perturbed_fork_time h hh (range (J+1)) ζ η hζ hη hSmall
    have H1 := mul_le_mul_of_nonneg_left H0 hC
    refine H1.trans_eq ?_
    dsimp [C]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
