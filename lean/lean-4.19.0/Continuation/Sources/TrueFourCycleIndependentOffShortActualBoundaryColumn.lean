module

public import TrueFourCycleIndependentOffShortActualRejectionColumn
public import TrueFourCycleIndependentOffShortReleaseCutCost
public import TrueFourCycleIndependentOffShortTruePivotClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On the same stopped host, the head and upper removals are paid by
the true positive pivot column. The exact legal word length is used
before the scalar factorial bound. -/
theorem off_short_actual_port_boundary_column
    (N d B L J a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (ha : a≤L) (hb : b≤L) (h ζ : ℝ) (hh : 1≤h) (hζ : 0≤ζ)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let S := degreeGateNormHorizon h
    let x := S*(2*(1+ζ))
    let A (e : CutEdge G) := offShortActualPortWordsAtRoot N d a b J G e p
    let m (W : List (OffFreshBackwardMove G T)) :=
      degreeGateModelQ h 1*degreeGateForkMass h a b (W.length+1) 1
    (∑ e : CutEdge G, ((∑ W∈(A e).filter (fun W=>W.length<B),m W) +
      (∑ W∈(A e).filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),m W))) ≤
      (degreeGateModelQ h 1*((a+b).choose a:ℝ)*S^(1+a+b)*h⁻¹^(1+a+b))*
        ((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2) := by
  intro T S x A m
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let s := offShortActualLocalStart N d a b G p
  let f := offShortActualLocalPivot N d a b G p
  let q := degreeGateModelQ h 1
  let D (e : CutEdge G) (k : ℕ) := offShortTrueBackToRoot hw e k s
  let C := q*((a+b).choose a:ℝ)*S^(1+a+b)*h⁻¹^(1+a+b)
  have hh' : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  have hC : 0≤C := by unfold C; positivity
  have hD (e : CutEdge G) k (W : List (OffFreshBackwardMove G T)) (hW : W∈D e k) :
      W.length=k := (off_short_true_back_to_root_legal hw e k s W hW).1
  have hFilter (Q : ℕ→Prop) [DecidablePred Q] (e : CutEdge G) :
      ((A e).filter (fun W=>Q W.length)) =
        ((range (J+1)).filter Q).biUnion (D e) := by
    ext W
    simp only [A,offShortActualPortWordsAtRoot,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨k,hk,hw⟩,hQ⟩
      exact ⟨k,⟨hk,hD e k W hw ▸ hQ⟩,hw⟩
    · rintro ⟨k,⟨hk,hQ⟩,hw⟩
      exact ⟨⟨k,hk,hw⟩,(hD e k W hw).symm ▸ hQ⟩
  have hSum (Q : ℕ→Prop) [DecidablePred Q] (e : CutEdge G) :
      (∑ W∈(A e).filter (fun W=>Q W.length),m W) =
        ∑ k∈(range (J+1)).filter Q,((D e k).card:ℝ)*(q*degreeGateForkMass h a b (k+1) 1) := by
    rw [hFilter,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ _W∈D e k,q*degreeGateForkMass h a b (k+1) 1 := by
          exact Finset.sum_congr rfl (fun W hW=>by simp only [m,q,hD e k W hW])
        _ = _ := by simp
    · intro k _ l _ hn
      apply Finset.disjoint_left.mpr
      intro W hk hl
      exact hn ((hD e k W hk).symm.trans (hD e l W hl))
  have hPrice (k : ℕ) : (∑ e : CutEdge G,((D e k).card:ℝ)*
      (q*degreeGateForkMass h a b (k+1) 1)) ≤ C*(x^k/(k.factorial:ℝ)) := by
    have hCard (e : CutEdge G) : ((D e k).card:ℝ) =
        h^k*(((offShortTrueIncidenceMatrix G T hw h)^k) e f) := by
      rw [←off_short_actual_operator_as_incidence_power,
        show f=s.1 from rfl, ← off_short_true_back_to_root_card_at_original_root hw h e s k]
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
  simp_rw [hSum (fun k=>k<B),hSum (fun k=>B≤k ∧ J<k+1+a+b)]
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s:=(Finset.univ : Finset (CutEdge G)))]
  refine (add_le_add (Finset.sum_le_sum (fun k _=>hPrice k))
    (Finset.sum_le_sum (fun k _=>hPrice k))).trans ?_
  simp only [←Finset.mul_sum,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hC
  have hRest := off_short_release_two_finite_cut_costs B J L a b ha hb h S ζ
    hh hS hζ hSmall hClock
  refine (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk=>?_)
    (fun _ _ _=>by positivity)) _).trans hRest
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
