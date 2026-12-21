module

public import TrueFourCycleCappedMixedEntropy
@[expose] public section

/-! Sum the finite true first-crossing certificates. There is no need
to stamp a real pivot at a stop possibly reached before that pivot.
The outstanding n factor is the *newborn label*, paired with its
two required host spokes via n p^2. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open MeasureTheory
open scoped BigOperators
noncomputable section

abbrev CappedMixedPacketIndex (n r q C J M : ℕ) :=
  Σ b : Fin M, Σ j : Fin (q+1), CappedMixedShape n r b.val j.val (q-j.val) C J

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem capped_mixed_clock_series
    {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h)) (n r q C J M : ℕ)
    (A : (h : H) → Set (X h))
    (covered : CappedMixedPacketIndex n r q C J M → (h : H) → Set (X h))
    (ok : CappedMixedPacketIndex n r q C J M → H → Bool)
    {p α π β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hπ : 0 ≤ π) (hβ : 0 ≤ β)
    (hCover : ∀ h, h ∈ prefixes.outcomes → ∀ x ∈ A h, ∃ w, x ∈ covered w h)
    (hSupport : ∀ w h, ∀ x ∈ covered w h, ok w h = true)
    (hSpread : ∀ w, prob prefixes (ok w) ≤ π*p^(r+q+2*(w.1.val+1)))
    (hBound : ∀ w h, h ∈ prefixes.outcomes → ok w h = true →
      (clock h (covered w h)).toReal ≤ β*α^w.1.val/(w.1.val.factorial : ℝ)) :
    let E := 2*q+C+1
    let R : ℝ := (r+q+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    let W : ℝ := ((q+1)*n*27^C*(r+q+1)^C*2^E : ℕ)
    mixedClockMass prefixes clock A ≤
      (π*β*p^(r+q+2)*W) *
        (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  dsimp only
  let E := 2*q+C+1
  let R : ℝ := (r+q+1 : ℕ)
  let N : ℝ := (27^3*n*J : ℕ)
  let W₀ : ℝ := (n*27^C*(r+q+1)^C*2^E : ℕ)
  let W : ℝ := ((q+1)*n*27^C*(r+q+1)^C*2^E : ℕ)
  let L₀ := π*β*p^(r+q+2)*W₀
  let L := π*β*p^(r+q+2)*W
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (by omega : 1 ≤ r+q+1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hW₀ : 0 ≤ W₀ := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L,W]; positivity
  have hSum := mixed_marked_clock_cover (I := Unit) prefixes clock hFinite
    (fun _ => A) covered (fun _ _ => some ()) ok
    (fun w => β*α^w.1.val/(w.1.val.factorial:ℝ)) (fun _ => by positivity)
    (fun _ h hh x hx => by
      obtain ⟨w,hw⟩ := hCover h hh x hx
      exact ⟨w,by simp,hw⟩) hSupport hBound
  have hs : mixedClockMass prefixes clock A ≤
      ∑ w : CappedMixedPacketIndex n r q C J M,
        prob prefixes (ok w)*(β*α^w.1.val/(w.1.val.factorial : ℝ)) := by
    simpa using hSum
  change mixedClockMass prefixes clock A ≤
    L*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α)))
  refine hs.trans ?_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ b : Fin M, L*((R+(b.val:ℝ))^E*(N*p^2*α)^b.val/(b.val.factorial : ℝ)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Fintype.sum_sigma]
      have hf (j : Fin (q+1)) :
          (∑ k : CappedMixedShape n r b.val j.val (q-j.val) C J,
            prob prefixes (ok ⟨b,j,k⟩)*(β*α^b.val/(b.val.factorial : ℝ))) ≤
          L₀*((R+(b.val:ℝ))^E*(N*p^2*α)^b.val/(b.val.factorial : ℝ)) := by
        have hJ : j.val+(q-j.val) = q := by have := j.isLt; omega
        have hEnt : (Fintype.card (CappedMixedShape n r b.val j.val (q-j.val) C J) : ℝ)
            ≤ N^b.val*W₀*(R+(b.val:ℝ))^E := by
          dsimp [N,W₀,R,E]
          exact_mod_cast capped_mixed_shape_entropy n r b.val j.val (q-j.val) q C J hJ
        calc
          _ ≤ ∑ _k : CappedMixedShape n r b.val j.val (q-j.val) C J,
              (π*p^(r+q+2*(b.val+1)))*(β*α^b.val/(b.val.factorial : ℝ)) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hSpread ⟨b,j,k⟩) (by positivity)
          _ = (Fintype.card (CappedMixedShape n r b.val j.val (q-j.val) C J) : ℝ) *
              ((π*p^(r+q+2*(b.val+1)))*(β*α^b.val/(b.val.factorial : ℝ))) := by simp
          _ ≤ (N^b.val*W₀*(R+(b.val:ℝ))^E) *
              ((π*p^(r+q+2*(b.val+1)))*(β*α^b.val/(b.val.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hEnt (by positivity)
          _ = _ := by
            dsimp only [L₀]
            rw [show r+q+2*(b.val+1)=r+q+2+2*b.val by omega,
              pow_add p (r+q+2),pow_mul p 2 b.val,mul_pow,mul_pow]
            ring
      calc
        _ ≤ ∑ _j : Fin (q+1), L₀*((R+(b.val:ℝ))^E*(N*p^2*α)^b.val/(b.val.factorial : ℝ)) :=
          Finset.sum_le_sum fun j _ => hf j
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          dsimp [L,L₀,W,W₀]
          push_cast
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => (R+(b:ℝ))^E*(N*p^2*α)^b/(b.factorial : ℝ))]
      exact polynomial_exponential_envelope hR (by positivity) E M

end
end JSP960.TrueFourCycle
