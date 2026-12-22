module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshBadMassStopped
public import TrueFourCycleIndependentOffShortActualBoundaryColumn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_fresh_actual_removed_column
    (N B L J a b : ℕ) (G : Graph) (ha : a≤L) (hb : b≤L)
    (h ζ : ℝ) (hh : 1≤h) (hζ : 0≤ζ)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e then (1:ℝ) else 0)≤2*(1+ζ)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let x := S*(2*(1+ζ))
    ∀ s : OffFreshBackwardState G,
    (∑ e : CutEdge G,∑ k∈range J,
      ((offShortFreshActualRemovedWords hw e s J B a b k).card:ℝ)*
        (h*(q*degreeGateForkMass h a b (k+1) 1)))≤
    h*((q*((a+b).choose a:ℝ)*S^(1+a+b)*h⁻¹^(1+a+b))*
        ((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2)+
      q*(∑ k∈range (J+1),((offShortFreshActualPortBadBank hw s k).card:ℝ)*
        degreeGateForkMass h a b (k+1) 1)) := by
  intro T hw S q x s
  let f := s.1
  let D (e : CutEdge G) k := offShortTrueBackToRoot hw e k s
  let C := q*((a+b).choose a:ℝ)*S^(1+a+b)*h⁻¹^(1+a+b)
  have hh' : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  have hC : 0≤C := by unfold C; positivity
  have hPrice (k : ℕ) : (∑ e : CutEdge G,((D e k).card:ℝ)*
      (q*degreeGateForkMass h a b (k+1) 1)) ≤ C*(x^k/(k.factorial:ℝ)) := by
    have hCard (e : CutEdge G) : ((D e k).card:ℝ) =
        h^k*(((offShortTrueIncidenceMatrix G T hw h)^k) e f) := by
      rw [←off_short_actual_operator_as_incidence_power,
        ← off_short_true_back_to_root_card_at_original_root hw h e s k]
      change _ = h^k*(h⁻¹^k*((D e k).card:ℝ))
      rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hh'.ne',one_pow,one_mul]
    let w := 2*(1+ζ)
    have hw₀ : 0≤w := by unfold w; positivity
    have hMaj := off_short_true_backward_row_majorant G T hw h w hh' hw₀ hRow k f
    have hF := off_short_one_port_fork_majorant h hh' a b k
    simp_rw [hCard]
    calc
      _ = q*(h^k*degreeGateForkMass h a b (k+1) 1)*
          (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ ≤ q*(h^k*degreeGateForkMass h a b (k+1) 1)*w^k := by
        rw [off_short_true_incidence_power_fixed_pivot G T hw h,
          off_short_true_incidence_row_as_walk]
        exact mul_le_mul_of_nonneg_left hMaj (mul_nonneg hq
          (mul_nonneg (pow_nonneg hh'.le _) (degree_gate_fork_mass_pos h hh' a b (k+1))))
      _ ≤ q*(_)*w^k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hq)
          (pow_nonneg hw₀ _)
      _ = _ := by unfold C x w S; simp only [mul_pow]; ring

  let A (k : ℕ) := ∑ e : CutEdge G,((D e k).card:ℝ)*(q*degreeGateForkMass h a b (k+1) 1)
  let Z (k : ℕ) := q*(((offShortFreshActualPortBadBank hw s k).card:ℝ)*
    degreeGateForkMass h a b (k+1) 1)
  have hPos (k : ℕ) : 0≤q*degreeGateForkMass h a b (k+1) 1 :=
    mul_nonneg hq (degree_gate_fork_mass_pos h hh' a b (k+1))
  have hCell (k : ℕ) :
      (∑ e : CutEdge G,((offShortFreshActualRemovedWords hw e s J B a b k).card:ℝ)*
        (q*degreeGateForkMass h a b (k+1) 1)) ≤
      (if k<B then A k else 0)+(if J<k+1+a+b then A k else 0)+Z k := by
    by_cases hHead : k<B
    · simp only [offShortFreshActualRemovedWords,show ¬B≤k by omega,false_and,not_false_eq_true,
        Finset.filter_true_of_mem (fun _ _=>True.intro),ite_eq_left hHead]
      change A k ≤ _
      have hZ : 0≤Z k := mul_nonneg hq (mul_nonneg (by positivity) (degree_gate_fork_mass_pos h hh' a b (k+1)))
      have hA : 0≤A k := Finset.sum_nonneg fun e _=>mul_nonneg (by positivity) (hPos k)
      split <;> linarith
    · by_cases hUpper : J<k+1+a+b
      · simp only [offShortFreshActualRemovedWords,show ¬k+1+a+b≤J by omega,and_false,
          false_and,not_false_eq_true,Finset.filter_true_of_mem (fun _ _=>True.intro),
          ite_eq_right hHead,ite_eq_left hUpper,zero_add]
        change A k ≤ A k+Z k
        have : 0≤Z k := mul_nonneg hq (mul_nonneg (by positivity) (degree_gate_fork_mass_pos h hh' a b (k+1)))
        linarith
      · have hInclude (e : CutEdge G) : offShortFreshActualRemovedWords hw e s J B a b k ⊆
          (D e k).filter (fun W=>∃ j<k,offFreshActualBadLabelAt s W j) := by
          intro W hW
          obtain ⟨hW,hBad⟩ := Finset.mem_filter.mp hW
          have hAt : ¬∀ j,¬offFreshActualBadLabelAt s W j :=
            fun hOk=>hBad ⟨by omega,by omega,hOk⟩
          obtain ⟨j,hj⟩ := not_forall.mp hAt
          have hj' := not_not.mp hj
          exact Finset.mem_filter.mpr ⟨hW,⟨j,
            (off_short_old_label_lt_length W s j hj').trans_eq
              (off_short_true_back_to_root_legal hw e k s W hW).1,hj'⟩⟩
        simp only [ite_eq_right hHead,ite_eq_right hUpper,zero_add]
        unfold Z
        rw [←off_short_fresh_actual_port_bad_bank_card hw s k,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_le_sum fun e _=>
          (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card (hInclude e)))
            (hPos k)).trans_eq (by ring)
  have hRange : range J⊆range (J+1) := range_mono (by omega)
  have hSeq (k : ℕ) : 0≤x^k/(k.factorial:ℝ) := by unfold x; positivity
  have hCuts := off_short_release_two_finite_cut_costs B J L a b ha hb h S ζ
    hh hS hζ hSmall hClock
  have hAB :
      (∑ k∈range J,((if k<B then A k else 0)+(if J<k+1+a+b then A k else 0))) ≤
      C*((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2) := by
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
    refine (add_le_add (Finset.sum_le_sum (fun k _=>hPrice k))
      (Finset.sum_le_sum (fun k _=>hPrice k))).trans ?_
    simp only [←Finset.mul_sum,←mul_add]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk=>mem_filter.mpr ⟨hRange (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩) (fun k _ _=>hSeq k))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk=>mem_filter.mpr ⟨hRange (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩) (fun k _ _=>hSeq k))).trans hCuts
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ h (q * _), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hh'.le
  refine (Finset.sum_le_sum (fun k _=>hCell k)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add hAB ?_
  unfold Z
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hRange
    (fun k _ _=>mul_nonneg (by positivity) (degree_gate_fork_mass_pos h hh' a b (k+1)))) hq

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
