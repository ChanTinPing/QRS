module

public import TrueFourCycleIndependentOffThickRestrictedGramPhysicalWeights
public import BookPrivateCavitySameMStaticTrueDegreeGateHostScaledMassGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact accepted affine-grid scalar for the thick signed restricted
Gram. The sharp exponent comes from a genuine inverse-third grid sum,
not count-of-steps times the thin endpoint's worst per-step cost. -/
theorem off_thick_restricted_cubic_grid
    (N : ℕ) (hN : 12≤N) (C κ : ℝ) (hC : 0≤C) :
    let H := actualCut (3/20 : ℝ) N
    let _p := sharedBFLp N
    let h := sharedBFLD N
    (∑ i∈range H,C*(N:ℝ)^(1/2+κ)/(h i)^(9/4:ℝ))≤
      (C/6)*(N:ℝ)^(59/40+κ) := by
  intro H p h
  let M : ℝ := (N.choose 2:ℝ)
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hM : 0<M := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast Nat.choose_pos (by omega : 2≤N)
  have hM2 : M≤(N:ℝ)^2 := by unfold M; rw [Nat.cast_choose_two]; nlinarith
  obtain ⟨hFrac,_,_,_⟩ := integer_cut_polynomial_corridor
    (show 0≤(3/20:ℝ) by norm_num) (show (3/20:ℝ)≤1/2 by norm_num) hN
  have hPH : (N:ℝ)^(-7/20:ℝ)≤p H := by
    change _≤actualFraction (3/20:ℝ) N
    simpa only [polynomialTarget, show (3/20:ℝ) - 1/2 = -7/20 by norm_num] using hFrac
  have hPH' : 0<p H := (Real.rpow_pos_of_pos hN0 _).trans_le hPH
  have hMass : 0<M-3*(H:ℝ) := by
    have hp : 0<(M-3*(H:ℝ))/M := hPH'
    exact (div_pos_iff_of_pos_right hM).mp hp
  have hPi (i : ℕ) (hi : i∈range H) : p H≤p i := by
    change (M-3*(H:ℝ))/M≤(M-3*(i:ℝ))/M
    have hi' : (i:ℝ)≤H := by exact_mod_cast (mem_range.mp hi).le
    exact div_le_div_of_nonneg_right (by linarith) hM.le
  let K := C*(N:ℝ)^(1/4+κ)*(p H)^(-3/2:ℝ)
  have hK : 0≤K := by unfold K; positivity
  have hStep (i : ℕ) (hi : i∈range H) :
      C*(N:ℝ)^(1/2+κ)/(h i)^(9/4:ℝ) ≤ K/((N:ℝ)^2*(p i)^3) := by
    have hp : 0<p i := hPH'.trans_le (hPi i hi)
    have hDe : h i=(N:ℝ)*(p i)^2 := rfl
    have hpPow : (p i)^(-3/2:ℝ)≤(p H)^(-3/2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos hPH' (hPi i hi) (by norm_num)
    have hPiPow : (p i)^(9/2:ℝ)=(p i)^3*(p i)^(3/2:ℝ) := by
      rw [←Real.rpow_natCast (p i),←Real.rpow_add hp]; congr 1; norm_num
    rw [hDe,Real.mul_rpow hN0.le (by positivity),←Real.rpow_natCast (p i),
      ←Real.rpow_mul hp.le]
    rw [show ((2:ℕ):ℝ)*(9/4:ℝ)=9/2 by norm_num]
    rw [hPiPow]
    have hNN : (N:ℝ)^(1/2+κ)/(N:ℝ)^(9/4:ℝ)=(N:ℝ)^(1/4+κ)/(N:ℝ)^2 := by
      rw [←Real.rpow_natCast (N:ℝ),←Real.rpow_sub hN0,←Real.rpow_sub hN0]
      congr 1; push_cast; ring
    have hE : C*(N:ℝ)^(1/2+κ)/((N:ℝ)^(9/4:ℝ)*((p i)^3*(p i)^(3/2:ℝ)))=
        C*((N:ℝ)^(1/2+κ)/(N:ℝ)^(9/4:ℝ))*(p i)^(-3/2:ℝ)/(p i)^3 := by
      rw [show (-3/2:ℝ) = -(3/2:ℝ) by ring, Real.rpow_neg hp.le]
      ring
    rw [hE,hNN]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpPow (by positivity)) (by positivity)).trans_eq ?_
    unfold K
    ring
  have hGrid := degree_gate_prefix_grid_scaled_early (N:ℝ) M K H hN0 hM hM2 hK hMass
  calc
    _ ≤ ∑ i∈range H,K/((N:ℝ)^2*(p i)^3) := Finset.sum_le_sum hStep
    _ ≤ K/(6*(p H)^2) := hGrid
    _ = (C/6)*(N:ℝ)^(1/4+κ)*(p H)^(-7/2:ℝ) := by
      unfold K
      have hp : (p H)^(-3/2:ℝ)/(p H)^2=(p H)^(-7/2:ℝ) := by
        rw [←Real.rpow_natCast (p H),←Real.rpow_sub hPH']; congr 1; norm_num
      rw [←hp]
      ring
    _ ≤ (C/6)*(N:ℝ)^(1/4+κ)*((N:ℝ)^(-7/20:ℝ))^(-7/2:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hPH (by norm_num))
        (by positivity)
    _ = _ := by rw [←Real.rpow_mul hN0.le,mul_assoc,←Real.rpow_add hN0]; congr 2; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
