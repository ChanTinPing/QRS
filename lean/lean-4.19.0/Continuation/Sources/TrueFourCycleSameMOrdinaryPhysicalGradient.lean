module

public import TrueFourCycleSameMOrdinaryPhysicalRim
@[expose] public section

/-! Source-only: the native ordinary group scores use one entry per
canonical live physical edge, not a doubled directed-pair table. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem ordinary_signed_gradient_symm {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→ℝ) (hA : ∀ i j,A i j=A j i) (i j : V) :
    signedGradient A i j=signedGradient A j i := by
  unfold signedGradient
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
  have h : (v≠i ∧ v≠j ∧ u≠i ∧ u≠j ∧ v≠u) ↔
      (u≠j ∧ u≠i ∧ v≠j ∧ v≠i ∧ u≠v) := by
    exact ⟨fun ⟨a,b,c,d,e⟩=>⟨d,c,b,a,Ne.symm e⟩,fun ⟨a,b,c,d,e⟩=>⟨d,c,b,a,Ne.symm e⟩⟩
  by_cases hx : v≠i ∧ v≠j ∧ u≠i ∧ u≠j ∧ v≠u
  · rw [ite_eq_left hx, ite_eq_left (h.mp hx),hA i v,hA v u,hA u j]
    ring
  · rw [ite_eq_right hx,ite_eq_right (mt h.mpr hx)]

def ordinaryPhysicalGradient (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph) (e : Edge) : ℝ :=
  if h : e.1<n ∧ e.2<n then
    ordinaryPrivateGradient n base q₀ G ⟨e.1,h.1⟩ ⟨e.2,h.2⟩
  else 0

theorem ordinary_centered_private_symm (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph) (i j : Fin n) :
    signedCenter (nativePrefixGradientField n G base) q₀ i j =
      signedCenter (nativePrefixGradientField n G base) q₀ j i := by
  by_cases h : i=j
  · subst j
    rfl
  · simp only [signedCenter,ite_eq_right h,ite_eq_right (Ne.symm h),ordinary_native_private_symm n base G i j]

theorem ordinary_physical_gradient_entry (n : ℕ) (base : Offer) (q₀ : ℝ) (G : Graph) (i j : Fin n) :
    ordinaryPhysicalGradient n base q₀ G (canonicalEdge i.val j.val) =
      ordinaryPrivateGradient n base q₀ G i j := by
  unfold ordinaryPhysicalGradient
  have hSym : ordinaryPrivateGradient n base q₀ G j i=ordinaryPrivateGradient n base q₀ G i j :=
    ordinary_signed_gradient_symm _ (ordinary_centered_private_symm n base q₀ G) j i
  by_cases h : i.val≤j.val
  · simp only [canonicalEdge,min_eq_left h,max_eq_right h,dite_eq_left (show i.val < n ∧ j.val < n from ⟨i.isLt,j.isLt⟩)]
  · have h' : j.val ≤ i.val := le_of_not_ge h
    simpa only [canonicalEdge,min_eq_right h',max_eq_left h',dite_eq_left (show j.val < n ∧ i.val < n from ⟨j.isLt,i.isLt⟩)] using hSym

theorem ordinary_private_linear_physical_sum (n : ℕ) (base : Offer) (q₀ : ℝ)
    (G : Graph) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) (t : Offer) :
    ordinaryPrivateLinearJump n base q₀ G t =
      ∑ e∈G.toFinset,ordinaryPhysicalGradient n base q₀ G e*
        (degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) (removeOffer G t)-
         degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) G) := by
  let F (e : Edge) := degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n)
  let f (e : Edge) := ordinaryPhysicalGradient n base q₀ G e*(F e (removeOffer G t)-F e G)
  have hRead (i j : Fin n) :
      ordinaryPrivateGradient n base q₀ G i j*ordinaryPrivateFieldJump n base G t i j =
        if i≠j ∧ canonicalEdge i.val j.val∈G then f (canonicalEdge i.val j.val) else 0 := by
    by_cases h : i=j
    · subst j
      simp [ordinaryPrivateFieldJump,nativePrefixGradientField]
    · by_cases he : canonicalEdge i.val j.val∈G
      · have hLive : i≠j ∧ canonicalEdge i.val j.val∈G := ⟨h,he⟩
        simp only [ite_eq_left hLive,f,F,ordinary_physical_gradient_entry,ordinaryPrivateFieldJump,
          nativePrefixGradientField,ite_eq_right h]
      · have hAfter : canonicalEdge i.val j.val∉removeOffer G t := fun hh=>he (mem_of_mem_remove hh)
        unfold ordinaryPrivateFieldJump
        rw [ordinary_native_private_vanish n base _ i j hAfter,ordinary_native_private_vanish n base G i j he,sub_zero,mul_zero]
        simp only [he,and_false,ite_false]
  unfold ordinaryPrivateLinearJump
  simp_rw [hRead]
  exact ordinary_unordered_physical_edge_sum n G hG f

/-- This is the unaveraged native signed grouped pay, with exactly the
same base, center, and physical catalogue as the actual score jump. -/
theorem ordinary_private_linear_physical_curvature (n : ℕ) (base : Offer) (q₀ : ℝ)
    (G : Graph) (hNo : G.Nodup) (hSub : ∀ e∈G,e∈physicalCompleteGraph n)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) :
    let T := liveProposals (physicalCompleteOffers n) G
    ordinaryLiveMean (physicalCompleteOffers n) (fun _ S t=>ordinaryPrivateLinearJump n base q₀ S t) 0 G =
      (∑ e∈G.toFinset,ordinaryPhysicalGradient n base q₀ G e*
        (∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*degreeGateNativeRootCurvLimit n G e t base a))/T.card := by
  intro T
  unfold ordinaryLiveMean
  apply congrArg (fun z : ℝ=>z/(T.card:ℝ))
  simp_rw [ordinary_private_linear_physical_sum n base q₀ G hG]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [←mul_sum]
  have hE : e∈G := List.mem_toFinset.mp he
  have hm : e∈(physicalCompleteGraph n).toFinset.filter (fun e=>e∈G) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (hSub e hE),hE⟩
  have h := degree_gate_exact_physical_drift n G base e hm hNo
  dsimp only at h
  exact congrArg (fun z=>ordinaryPhysicalGradient n base q₀ G e*z) h

#print axioms ordinary_physical_gradient_entry
#print axioms ordinary_private_linear_physical_curvature
end
end JSP960.TrueFourCycle
