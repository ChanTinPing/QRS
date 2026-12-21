module

public import TrueFourCycleMarkedAnneal
public import BookJointSurvivalMixedSeries
@[expose] public section

/-! Sum the genuinely marked clock packets. Their ordered clock
volumes offset the exponential number of labelled forest histories;
the two pivot dictionary positions contribute only a polynomial. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem stamped_mixed_clock_series
    {H I : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)] [Fintype I]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h)) (n r j c J M : ℕ)
    (A : I → (h : H) → Set (X h))
    (covered : (Σ b : Fin M, StampedMixedShape n r b.val j c J) → (h : H) → Set (X h))
    (mark : (Σ b : Fin M, StampedMixedShape n r b.val j c J) → H → Option I)
    (ok : (Σ b : Fin M, StampedMixedShape n r b.val j c J) → H → Bool)
    {p α π β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hπ : 0 ≤ π) (hβ : 0 ≤ β)
    (hCover : ∀ i h, h ∈ prefixes.outcomes → ∀ x ∈ A i h,
      ∃ k, mark k h = some i ∧ x ∈ covered k h)
    (hSupport : ∀ k h, ∀ x ∈ covered k h, ok k h = true)
    (hSpread : ∀ k, prob prefixes (ok k) ≤ π*p^(r+j+2*k.1.val))
    (hBound : ∀ k h, h ∈ prefixes.outcomes → ok k h = true →
      (clock h (covered k h)).toReal ≤ β * α^k.1.val/(k.1.val.factorial : ℝ)) :
    let E := (2*c+2)*j+2
    let R : ℝ := (r+j+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    (∑ i, mixedClockMass prefixes clock (A i)) ≤
      (π*β*p^(r+j)*((27^c)^j*2^E : ℕ)) *
      (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  dsimp only
  let E := (2*c+2)*j+2
  let R : ℝ := (r+j+1 : ℕ)
  let N : ℝ := (27^3*n*J : ℕ)
  let C : ℝ := ((27^c)^j*2^E : ℕ)
  let L := π*β*p^(r+j)*C
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (by omega : 1 ≤ r+j+1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change (∑ i, mixedClockMass prefixes clock (A i)) ≤
    L*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α)))
  have hSum := mixed_marked_clock_cover prefixes clock hFinite A covered mark ok
    (fun k => β*α^k.1.val/(k.1.val.factorial:ℝ)) (fun _ => by positivity) hCover hSupport hBound
  refine hSum.trans ?_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ b : Fin M, L*((R+(b.val:ℝ))^E*(N*p^2*α)^b.val/(b.val.factorial : ℝ)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        _ ≤ ∑ _k : StampedMixedShape n r b.val j c J,
            (π*p^(r+j+2*b.val))*(β*α^b.val/(b.val.factorial : ℝ)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hSpread ⟨b,k⟩) (by positivity)
        _ = (Fintype.card (StampedMixedShape n r b.val j c J) : ℝ) *
            ((π*p^(r+j+2*b.val))*(β*α^b.val/(b.val.factorial : ℝ))) := by simp
        _ ≤ (N^b.val*C*(R+(b.val:ℝ))^E) *
            ((π*p^(r+j+2*b.val))*(β*α^b.val/(b.val.factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h : (Fintype.card (StampedMixedShape n r b.val j c J):ℝ) ≤
              (((27^3*n*J)^b.val*((27^c)^j*2^((2*c+2)*j+2)) *
                (r+b.val+j+1)^((2*c+2)*j+2) : ℕ) : ℝ) := by
            exact_mod_cast stamped_mixed_shape_card n r b.val j c J
          rw [show r+b.val+j+1=r+j+1+b.val by omega] at h
          dsimp [N,C,R,E]
          push_cast at h ⊢
          exact h
        _ = _ := by
          dsimp [L]
          rw [pow_add p (r+j),pow_mul p 2 b.val,mul_pow,mul_pow]
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ =>
        (R+(b:ℝ))^E*(N*p^2*α)^b/(b.factorial : ℝ))]
      exact polynomial_exponential_envelope hR (by positivity) E M

end
end JSP960.TrueFourCycle

