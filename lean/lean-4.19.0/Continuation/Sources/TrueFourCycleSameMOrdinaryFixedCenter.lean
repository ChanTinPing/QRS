module

public import TrueFourCycleSameMOrdinaryTaylorBudget
public import TrueFourCycleSameMOrdinaryStoppedRank
public import TrueFourCyclePrefixSignedGradientNative
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompleteInitialPay
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDrift
@[expose] public section

/-! Source-only: the score is exactly the unbanned native private field.
The same deterministic q₀ is used before and after each removal. No
actual final conditional forecast is put into the adapted drift. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

def ordinaryPrivateC4 (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph) : ℝ :=
  signedC4 (signedCenter (nativePrefixGradientField n G base) q₀)

def ordinaryPrivateGradient (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph)
    (i j : Fin n) : ℝ :=
  signedGradient (signedCenter (nativePrefixGradientField n G base) q₀) i j

def ordinaryPrivateFieldJump (n : ℕ) (base : Offer) (G : Graph) (u : Offer)
    (i j : Fin n) : ℝ :=
  nativePrefixGradientField n (removeOffer G u) base i j-nativePrefixGradientField n G base i j

def ordinaryPrivateLinearJump (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph) (u : Offer) : ℝ :=
  (1/2:ℝ)*(∑ i : Fin n,∑ j : Fin n,
    ordinaryPrivateGradient n base q₀ G i j*ordinaryPrivateFieldJump n base G u i j)

theorem ordinary_native_private_symm (n : ℕ) (base : Offer) (G : Graph) (i j : Fin n) :
    nativePrefixGradientField n G base i j=nativePrefixGradientField n G base j i := by
  by_cases h : i=j
  · subst j
    rfl
  · have he : canonicalEdge i.val j.val=canonicalEdge j.val i.val := by
      simp [canonicalEdge,min_comm,max_comm]
    simp only [nativePrefixGradientField,ite_eq_right h,ite_eq_right (Ne.symm h),he]

theorem ordinary_native_private_vanish (n : ℕ) (base : Offer) (G : Graph) (i j : Fin n)
    (h : canonicalEdge i.val j.val∉G) :
    nativePrefixGradientField n G base i j = 0 := by
  have hEdge : canonicalEdge (canonicalEdge i.val j.val).1 (canonicalEdge i.val j.val).2 =
      canonicalEdge i.val j.val := by
    change (min (min i.val j.val) (max i.val j.val),
      max (min i.val j.val) (max i.val j.val)) = (min i.val j.val, max i.val j.val)
    rw [min_eq_left min_le_max, max_eq_right min_le_max]
  simp [nativePrefixGradientField,degreeGatePhysicalRootPay,hEdge,h]

theorem ordinary_native_private_jump_center (n : ℕ) (base : Offer) (q₀ : ℝ)
    (G : Graph) (u : Offer) (i j : Fin n) :
    signedCenter (nativePrefixGradientField n (removeOffer G u) base) q₀ i j-
      signedCenter (nativePrefixGradientField n G base) q₀ i j =
      ordinaryPrivateFieldJump n base G u i j := by
  unfold ordinaryPrivateFieldJump signedCenter
  ring

theorem ordinary_private_complete_initial_nonneg (n : ℕ) (hn : 3≤n)
    (base : Offer) (q₀ : ℝ) : 0≤ordinaryPrivateC4 n base q₀ (physicalCompleteGraph n) := by
  let G := physicalCompleteGraph n
  let i₀ : Fin n := ⟨0,by omega⟩
  let j₀ : Fin n := ⟨1,by omega⟩
  let ζ := nativePrefixGradientField n G base i₀ j₀
  have hMem (i j : Fin n) (h : i≠j) : canonicalEdge i.val j.val∈G := by
    apply Finset.mem_toList.mpr
    apply mem_physicalCompleteEdges.mpr
    have h' : i.val≠j.val := fun e=>h (Fin.ext e)
    unfold canonicalEdge
    by_cases H : i.val<j.val
    · simpa only [min_eq_left H.le,max_eq_right H.le] using And.intro H j.isLt
    · have H' : j.val < i.val := lt_of_le_of_ne (le_of_not_gt H) h'.symm
      simpa only [min_eq_right H'.le,max_eq_left H'.le] using And.intro H' i.isLt
  have h01 : i₀≠j₀ := by
    intro h
    have H : (0:ℕ)=1 := congrArg Fin.val h
    omega
  have hSame (i j : Fin n) (h : i≠j) : nativePrefixGradientField n G base i j=ζ := by
    unfold nativePrefixGradientField ζ
    simp only [ite_eq_right h]
    exact degree_gate_actual_complete_predictor_constant clockMeasure n hn base
      (canonicalEdge i.val j.val) (hMem i j h) (canonicalEdge i₀.val j₀.val) (hMem i₀ j₀ h01)
  change 0 ≤ signedC4 (signedCenter (nativePrefixGradientField n G base) q₀)
  unfold signedC4
  apply div_nonneg _ (by norm_num)
  refine sum_nonneg fun a _=>sum_nonneg fun b _=>sum_nonneg fun c _=>sum_nonneg fun d _=>?_
  by_cases H : distinctCycle a b c d
  · rcases H with ⟨hab,hac,had,hbc,hbd,hcd⟩
    have hKeep : distinctCycle a b c d := ⟨hab,hac,had,hbc,hbd,hcd⟩
    rw [ite_eq_left hKeep]
    unfold cycleWeight signedCenter
    simp only [ite_eq_right hab,ite_eq_right hbc,ite_eq_right hcd,ite_eq_right had.symm,sub_zero,
      hSame a b hab,hSame b c hbc,hSame c d hcd,hSame d a had.symm]
    rw [show (ζ-q₀)*(ζ-q₀)*(ζ-q₀)*(ζ-q₀)=(ζ-q₀)^4 by ring]
    positivity
  · rw [ite_eq_right H]

theorem ordinary_private_fixed_center_Taylor (n : ℕ) (base : Offer) (q₀ : ℝ)
    (G : Graph) (u : Offer) (S : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |signedCenter (nativePrefixGradientField n G base) q₀ i j|≤S i j)
    (hB : ∀ i j, |signedCenter (nativePrefixGradientField n (removeOffer G u) base) q₀ i j|≤S i j)
    (K : ℝ) (hK : 0≤K)
    (hOff : ∀ a c,a≠c → ∑ d,S c d*S d a ≤ K)
    (hPair : ∀ a b c d,S b c*S d a≤K) :
    |ordinaryPrivateC4 n base q₀ (removeOffer G u)-ordinaryPrivateC4 n base q₀ G-
      ordinaryPrivateLinearJump n base q₀ G u| ≤
      (3/4:ℝ)*K*(ordinaryEdgeMass (fun a b=>|ordinaryPrivateFieldJump n base G u a b|))^2 := by
  let A := signedCenter (nativePrefixGradientField n G base) q₀
  let B := signedCenter (nativePrefixGradientField n (removeOffer G u) base) q₀
  have hΔ (i j : Fin n) : B i j-A i j=ordinaryPrivateFieldJump n base G u i j :=
    ordinary_native_private_jump_center n base q₀ G u i j
  have hD (i : Fin n) : B i i-A i i=0 := by
    rw [hΔ]
    simp [ordinaryPrivateFieldJump,nativePrefixGradientField]
  have hS (i j : Fin n) : B i j-A i j=B j i-A j i := by
    rw [hΔ,hΔ]
    unfold ordinaryPrivateFieldJump
    rw [ordinary_native_private_symm n base _ i j,ordinary_native_private_symm n base G i j]
  have H := ordinaryC4_distinct_Taylor A B S hA hB hD hS K hK hOff hPair
  dsimp only at H
  simpa only [hΔ,ordinaryPrivateC4,ordinaryPrivateLinearJump,ordinaryPrivateGradient,A,B] using H

/-- Normalize the already strict literal physical curvature by the
actual count of live offers. The leading signed gradient is unchanged. -/
theorem ordinary_private_linear_drift_exact (n : ℕ) (base : Offer) (q₀ : ℝ)
    (G : Graph) (hG : G.Nodup)
    (hSub : ∀ e∈G,e∈physicalCompleteGraph n) :
    let T := liveProposals (physicalCompleteOffers n) G
    let H (i j : Fin n) := if i≠j ∧ canonicalEdge i.val j.val∈G then
      ∑ u∈T,∫ a in (0:ℝ)..1,
        (1-a)*degreeGateNativeRootCurvLimit n G (canonicalEdge i.val j.val) u base a
      else 0
    ordinaryLiveMean (physicalCompleteOffers n) (fun _ S u=>ordinaryPrivateLinearJump n base q₀ S u) 0 G =
      ((1/2:ℝ)*(∑ i : Fin n,∑ j : Fin n, ordinaryPrivateGradient n base q₀ G i j*H i j))/T.card := by
  intro T H
  have hPoint (i j : Fin n) :
      (∑ u∈T,ordinaryPrivateFieldJump n base G u i j)=H i j := by
    by_cases hI : i=j
    · subst j
      simp [ordinaryPrivateFieldJump,nativePrefixGradientField,H]
    · by_cases hE : canonicalEdge i.val j.val∈G
      · have hMem : canonicalEdge i.val j.val∈
            (physicalCompleteGraph n).toFinset.filter (fun e=>e∈G) :=
          mem_filter.mpr ⟨List.mem_toFinset.mpr (hSub _ hE),hE⟩
        have hCurv := degree_gate_exact_physical_drift n G base (canonicalEdge i.val j.val) hMem hG
        dsimp only at hCurv
        simpa only [ordinaryPrivateFieldJump,nativePrefixGradientField,ite_eq_right hI,H,
          ite_eq_left (show i ≠ j ∧ canonicalEdge i.val j.val ∈ G from ⟨hI,hE⟩),T] using hCurv
      · have hAfter (u : Offer) : canonicalEdge i.val j.val∉removeOffer G u :=
          fun h=>hE (mem_of_mem_remove h)
        have hZero (u : Offer) : ordinaryPrivateFieldJump n base G u i j=0 := by
          unfold ordinaryPrivateFieldJump
          rw [ordinary_native_private_vanish n base _ i j (hAfter u),ordinary_native_private_vanish n base G i j hE,sub_zero]
        simp [hZero,H,hE]
  unfold ordinaryLiveMean ordinaryPrivateLinearJump
  rw [←mul_sum]
  congr 1
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,hPoint]

#print axioms ordinary_private_complete_initial_nonneg
#print axioms ordinary_private_fixed_center_Taylor
#print axioms ordinary_private_linear_drift_exact
end
end JSP960.TrueFourCycle
