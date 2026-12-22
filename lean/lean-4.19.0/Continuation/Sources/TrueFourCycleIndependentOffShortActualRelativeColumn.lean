module

public import TrueFourCycleIndependentOffShortActualOrderedCalibration
public import TrueFourCycleIndependentOffShortActualBackCardAtOriginalRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The only removal is the forward compatibility test. Summing
the marked type does not multiply the local port width: its type
is fixed by the actual port itself. -/
theorem off_short_actual_relative_column_count
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (h η : ℝ) (hh : 0<h)
    (hη : 0≤η) (hq : 0≤degreeGateModelQ h 1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    (∑ τ∈T,offShortActualRelativeWordBankPrice N d k B L J a b G base τ e hSort
      hComplete hD h η) ≤
      ∑ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
        (η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))*
        (h^k*(((offShortTrueIncidenceMatrix G T hw h)^k) e (offShortActualLocalPivot N d a b G p))) := by
  intro T hw
  let C := η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)
  have hC : 0≤C := mul_nonneg hη (mul_nonneg hq (degree_gate_fork_mass_pos h hh a b (k+1)))
  let P := degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G
  let W (p : P) := offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)
  have hCount (p : P) : ((W p).card:ℝ) =
      h^k*(((offShortTrueIncidenceMatrix G T hw h)^k) e (offShortActualLocalPivot N d a b G p)) := by
    rw [←off_short_actual_operator_as_incidence_power,
      show offShortActualLocalPivot N d a b G p = (offShortActualLocalStart N d a b G p).1 from rfl,
      ←off_short_true_back_to_root_card_at_original_root hw h e (offShortActualLocalStart N d a b G p) k]
    change _ = h^k*(h⁻¹^k*((W p).card:ℝ))
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hh.ne',one_pow,one_mul]
  have hτ (t : Offer) :
      offShortActualRelativeWordBankPrice N d k B L J a b G base t e hSort hComplete hD h η ≤
      ∑ p : P, if p.val.2.2=t then C*((W p).card:ℝ) else 0 := by
    by_cases ok : B≤k ∧ k+1+a+b≤J ∧ a≤L ∧ b≤L
    · let E := offShortActualNativeToCleanWordBank N d k B L J a b G base t e
        hSort hComplete ok.1 ok.2.1 hD ok.2.2.1 ok.2.2.2
      let S := (Finset.univ : Finset P).filter (fun p=>p.val.2.2=t)
      let M := S.sigma W
      let Q := Σ p : {p : P // p.val∈offShortCleanLocalPorts N d a b G ∧ p.val.2.2=t},
        {w // w∈(W p.val).filter (fun w=>B≤w.length ∧ w.length+1+a+b≤J ∧
          ∀ j,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p.val) w j)}
      let : Fintype Q := Fintype.ofEquiv _ E
      let F (x : Q) : M := ⟨⟨x.1.val,x.2.val⟩,Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.1.property.2⟩,
         (Finset.mem_filter.mp x.2.property).1⟩⟩
      have hF : Function.Injective F := by
        intro x y hxy
        cases x with
        | mk p x =>
          cases y with
          | mk p' y =>
            have hp₀ : p.val=p'.val := congrArg (fun z : M=>z.val.1) hxy
            have hp : p=p' := Subtype.ext hp₀
            subst p'
            have hW : x.val=y.val := by
              have hV := congrArg (fun z : M=>z.val) hxy
              exact eq_of_heq (Sigma.mk.inj_iff.mp hV).2
            have hSub : x=y := Subtype.ext hW
            cases hSub
            rfl
      have hCard := Fintype.card_le_of_injective F hF
      rw [offShortActualRelativeWordBankPrice,dite_eq_left ok]
      change (∑ _x : Q,C) ≤ _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      calc
        _ ≤ (M.card:ℝ)*C := mul_le_mul_of_nonneg_right (by
          rw [Fintype.card_coe] at hCard
          exact_mod_cast hCard) hC
        _ = _ := by
          rw [Finset.card_sigma,Nat.cast_sum,Finset.sum_mul,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p.val.2.2=t <;> simp [hp,mul_comm]
    · rw [offShortActualRelativeWordBankPrice,dite_eq_right ok]
      exact Finset.sum_nonneg (fun p _=>by split <;> positivity)
  calc
    _ ≤ ∑ τ∈T,∑ p : P,if p.val.2.2=τ then C*((W p).card:ℝ) else 0 :=
      Finset.sum_le_sum (fun t _=>hτ t)
    _ = ∑ p : P,∑ τ∈T,if p.val.2.2=τ then C*((W p).card:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ p : P,C*((W p).card:ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hm : p.val.2.2∈T
      · rw [Finset.sum_eq_single_of_mem p.val.2.2 hm]
        · simp
        · exact fun t _ ht=>ite_eq_right (Ne.symm ht)
      · refine le_trans (b:=(0:ℝ)) (Finset.sum_nonpos ?_) ?_
        · intro t ht
          rw [ite_eq_right (show p.val.2.2 ≠ t from fun he=>hm (he.symm ▸ ht))]
        exact mul_nonneg hC (Nat.cast_nonneg _)
    _ = _ := by simp only [hCount,C]; rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
