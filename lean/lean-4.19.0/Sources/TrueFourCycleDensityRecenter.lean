module

public import BookPrivateCavitySameMC4PhysicalCancellation
@[expose] public section

/-! Recenter the very same actual terminal adjacency matrix.
No statement interchanges the density of two intervention worlds.
The cubic shift vanishes only at the observed density. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedShiftPath (B : V → V → ℝ) : ℝ := cycleFold (markPath B)/2

def signedShiftPair (B : V → V → ℝ) : ℝ :=
  (4*cycleFold (markWedge B)+2*cycleFold (markOpp B))/8

theorem centered_edge_cycleFold_zero (A : V → V → Bool) (hZ : ∀ a,A a a=false)
    (hn : 2 ≤ Fintype.card V) :
    cycleFold (markEdge (centeredAdjacency A (observedDensity A))) = 0 := by
  let p := observedDensity A
  have h : cycleFold (markEdge (centeredAdjacency A p)) =
      cycleFold (markEdge (edgeWeight A))-p*cycleFold (fun _ _ _ _ : V => 1) := by
    rw [←cycleFold_mul,←cycleFold_sub]
    unfold cycleFold
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hC : distinctCycle a b c d
    · rw [ite_eq_left hC,ite_eq_left hC]
      simp [markEdge,centeredAdjacency,hC.1,edgeWeight]
    · rw [ite_eq_right hC,ite_eq_right hC]
  rw [h,cycleFold_edge A hZ hn,cycleFold_const]
  change 2*((Fintype.card V:ℝ)-2)*((Fintype.card V:ℝ)-3)*
    c4GraphMean (Fintype.card V) (((Fintype.card V:ℝ)-1)*p) -
      p*(8*c4GraphCircles (Fintype.card V)) = 0
  unfold c4GraphMean c4GraphCircles
  ring

theorem signed_c4_same_graph_recenter (A : V → V → Bool) (hZ : ∀ a,A a a=false)
    (hn : 2 ≤ Fintype.card V) (δ : ℝ) :
    let p := observedDensity A
    let B := centeredAdjacency A p
    signedC4 (centeredAdjacency A (p-δ)) - signedC4 B =
      δ*signedShiftPath B+δ^2*signedShiftPair B+δ^4*c4GraphCircles (Fintype.card V) := by
  intro p B
  let f (a b c d : V) := markFull B a b c d+δ*rots4 (markPath B) a b c d+
      δ^2*(rots4 (markWedge B) a b c d+(markOpp B a b c d+rotateF (markOpp B) a b c d))+
      δ^3*rots4 (markEdge B) a b c d+δ^4*1
  have hs : signedC4 (centeredAdjacency A (p-δ)) = cycleFold f/8 := by
    unfold signedC4 cycleFold
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h : distinctCycle a b c d
    · rw [ite_eq_left h,ite_eq_left h]
      obtain ⟨hab,_,had,hbc,_,hcd⟩ := h
      unfold f cycleWeight B markFull markPath markWedge markOpp markEdge rots4 rotateF
      simp only [centeredAdjacency,ite_eq_right hab,ite_eq_right hbc,ite_eq_right hcd,ite_eq_right (Ne.symm had)]
      ring
    · rw [ite_eq_right h,ite_eq_right h]
  have h0 : cycleFold (markEdge B) = 0 := centered_edge_cycleFold_zero A hZ hn
  rw [hs]
  unfold f
  simp only [cycleFold_add,cycleFold_mul,cycleFold_rots4_def,cycleFold_rotateF,h0,mul_zero,
    cycleFold_const]
  change (_/8) - (cycleFold (markFull B)/8) = _
  unfold signedShiftPath signedShiftPair
  ring

theorem recenter_error_from_signed_paths (A : V → V → Bool) (hZ : ∀ a,A a a=false)
    (hn : 2 ≤ Fintype.card V) (δ L : ℝ) (hL : 0 ≤ L)
    (hδ : |δ| ≤ (Fintype.card V:ℝ)^(-(7/10:ℝ)))
    (hPath : |signedShiftPath (centeredAdjacency A (observedDensity A))| ≤ L*(Fintype.card V:ℝ)^2)
    (hPair : |signedShiftPair (centeredAdjacency A (observedDensity A))| ≤
      L*(Fintype.card V:ℝ)^(5/2:ℝ)) :
    |signedC4 (centeredAdjacency A (observedDensity A-δ)) -
      signedC4 (centeredAdjacency A (observedDensity A))| ≤
      (2*L+1)*(Fintype.card V:ℝ)^(13/10:ℝ) := by
  let n : ℝ := Fintype.card V
  let B := centeredAdjacency A (observedDensity A)
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (Fintype.card V:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hn0 : 0 < n := by linarith
  have ha : |δ*signedShiftPath B| ≤ L*n^(13/10:ℝ) := by
    rw [abs_mul]
    apply (mul_le_mul hδ hPath (abs_nonneg _) (by positivity)).trans_eq
    rw [mul_left_comm,← Real.rpow_natCast n 2,← Real.rpow_add hn0]
    norm_num
  have hb : |δ^2*signedShiftPair B| ≤ L*n^(13/10:ℝ) := by
    rw [abs_mul,abs_pow]
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hδ _) hPair (abs_nonneg _) (by positivity)).trans
    rw [mul_left_comm,← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hL
  have hC : 0 ≤ c4GraphCircles n ∧ c4GraphCircles n ≤ n^4 := by
    by_cases h : Fintype.card V = 2
    · simp [n,h,c4GraphCircles]
    · have h3 : 3 ≤ n := by
        change (3:ℝ) ≤ (Fintype.card V:ℝ)
        exact_mod_cast (show 3 ≤ Fintype.card V by omega)
      unfold c4GraphCircles
      constructor
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn0.le (by linarith))
          (by linarith)) (by linarith)) (by norm_num)
      · have hw : n*(n-1)*(n-2)*(n-3) ≤ n*n*n*n := by
          gcongr <;> linarith
        nlinarith only [hw,show 0 ≤ n^4 by positivity]
  have hc : |δ^4*c4GraphCircles n| ≤ n^(13/10:ℝ) := by
    rw [abs_mul,abs_pow,abs_of_nonneg hC.1]
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hδ _) hC.2 hC.1 (by positivity)).trans
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_natCast n 4,← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [signed_c4_same_graph_recenter A hZ hn δ]
  have hm := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)
  exact hm.trans_eq (by ring)

end
end JSP960.TrueFourCycle
