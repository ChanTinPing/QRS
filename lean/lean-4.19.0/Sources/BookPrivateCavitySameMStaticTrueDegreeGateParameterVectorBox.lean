module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorDepth
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter Metric JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_vector_box (C : Catalog (E:=E) (T:=T)) (τ : T) :
    ∃ R≥(1:ℝ), ∀ n a,a∈Icc (0:ℝ) 1→∀ t∈Icc (0:ℝ) 1,
      ‖C.degreeGateParameterVectorDepth τ n a t‖≤R := by
  let B := (Fintype.card T:ℝ)
  let L : ℝ := 2+2*B
  let R : ℝ := 1+Real.exp L+L*Real.exp (2*L)+(2*L^2)*Real.exp (3*L)
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hB (e : E) : ((C.offers e).card:ℝ)≤B := by
    dsimp [B]
    exact_mod_cast Finset.card_le_univ (C.offers e)
  have hL : 0≤L := by dsimp [L]; positivity
  have hP : 0≤Real.exp L := (Real.exp_pos _).le
  have hQ : 0≤L*Real.exp (2*L) := by positivity
  have hS : 0≤(2*L^2)*Real.exp (3*L) := by positivity
  have hR : 1≤R := by dsimp [R]; linarith only [hP,hQ,hS]
  refine ⟨R,hR,?_⟩
  intro n a ha t ht
  have hR₀ : 0≤R := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg hR₀).2
  intro j
  apply (pi_norm_le_iff_of_nonneg hR₀).2
  intro k
  let J := C.degreeGateParameterDepth τ n j.1 j.2 t
  change ‖J.vec a k‖≤R
  have h1 : ENNReal.ofReal a≤1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  letI : Fact (ENNReal.ofReal a≤1) := ⟨h1⟩
  have hX := degree_gate_parameter_depth_value C τ n a ha j.1 j.2 t ht
  have hV := degree_gate_depth_bounds C τ (ENNReal.ofReal a) n j.1 j.2 t ht
  obtain ⟨hd,hdd,hddd⟩ := degree_gate_parameter_depth_bounds C τ B hB₀ hB a ha n j.1 j.2 t ht
  have ha1 : Real.exp (L*t)≤Real.exp L := Real.exp_monotone (by nlinarith only [hL,ht.2])
  have ha2 : L*Real.exp (2*L*t)≤L*Real.exp (2*L) := mul_le_mul_of_nonneg_left
    (Real.exp_monotone (by nlinarith only [hL,ht.2])) hL
  have ha3 : (2*L^2)*Real.exp (3*L*t)≤(2*L^2)*Real.exp (3*L) := mul_le_mul_of_nonneg_left
    (Real.exp_monotone (by nlinarith only [hL,ht.2])) (by positivity)
  rw [Real.norm_eq_abs]
  fin_cases k
  · change |J.v a|≤R
    change J.v a=_ at hX
    rw [hX,abs_of_nonneg hV.1]
    exact hV.2.trans (ht.2.trans hR)
  · exact hd.trans (ha1.trans (by dsimp [R]; linarith only [hP,hQ,hS]))
  · exact hdd.trans (ha2.trans (by dsimp [R]; linarith only [hP,hQ,hS]))
  · exact hddd.trans (ha3.trans (by dsimp [R]; linarith only [hP,hQ,hS]))

end
end JSP960.BookPrivateCavity
