module

public import BookJointSurvivalAssembly
public import BookJointSurvivalAnalytic
@[expose] public section

/-!
Aggregation of the timed witness masses. Per-certificate probabilities
are inputs; the sum counts only certified labelings/end references, never
an arbitrary permutation of all births or arbitrary repeated passages.
-/

namespace JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly
open scoped BigOperators

theorem timed_skeleton_family_bound {W : Type*} (D : OutcomeLaw W) (P : W → Bool)
    (J : ℕ → Type*) (packets : (m : ℕ) → Finset (J m)) (hit : (m : ℕ) → J m → W → Bool)
    (M b : ℕ) {N C A p R β : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ R) (hβ : 0 ≤ β)
    (hCard : ∀ m < M, ((packets m).card : ℝ) ≤ (N*C)^m*(R+(m : ℝ))^b)
    (hMass : ∀ m < M, ∀ cert ∈ packets m,
      prob D (hit m cert) ≤ β*(p^2*A)^m/(m.factorial : ℝ))
    (hCover : ∀ w ∈ D.outcomes, P w = true → ∃ m < M, ∃ c ∈ packets m, hit m c w = true) :
    prob D P ≤ β * (R^b*(b.factorial : ℝ)*Real.exp 1 *
      Real.exp (Real.exp 1*(N*C*p^2*A))) := by
  classical
  let stamps := (Finset.range M).sigma packets
  let Q : (Σ m, J m) → W → Bool := fun cert => hit cert.1 cert.2
  have hc : ∀ w ∈ D.outcomes, P w = true → ∃ c ∈ stamps, Q c w = true := by
    intro w hw hP
    obtain ⟨m,hm,cert,hc,hW⟩ := hCover w hw hP
    exact ⟨⟨m,cert⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm,hc⟩,hW⟩
  have hu := prob_cover D stamps P Q hc
  have hSum : ∀ m < M,
      (∑ c ∈ packets m, prob D (hit m c)) ≤
        β*((R+(m : ℝ))^b*(N*C*p^2*A)^m/(m.factorial : ℝ)) := by
    intro m hm
    calc
      _ ≤ ∑ _c ∈ packets m, β*(p^2*A)^m/(m.factorial : ℝ) :=
        Finset.sum_le_sum (fun c hc => hMass m hm c hc)
      _ = ((packets m).card : ℝ)*(β*(p^2*A)^m/(m.factorial : ℝ)) := by simp
      _ ≤ ((N*C)^m*(R+(m : ℝ))^b)*(β*(p^2*A)^m/(m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (hCard m hm) (by positivity)
      _ = _ := by
        rw [show N*C*p^2*A = (N*C)*(p^2*A) by ring,mul_pow]
        ring
  calc
    _ ≤ ∑ m ∈ Finset.range M, ∑ c ∈ packets m, prob D (hit m c) := by
      simpa [stamps,Finset.sum_sigma,Q] using hu
    _ ≤ ∑ m ∈ Finset.range M, β*((R+(m : ℝ))^b*(N*C*p^2*A)^m/(m.factorial : ℝ)) :=
      Finset.sum_le_sum (fun m hm => hSum m (Finset.mem_range.mp hm))
    _ = β * ∑ m ∈ Finset.range M, (R+(m : ℝ))^b*(N*C*p^2*A)^m/(m.factorial : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_exponential_envelope hR (by positivity) b M) hβ

/-- In particular, the completed j-defect bound has exactly the form fed
to the stopped relative ledger after the finite prefactor is priced. -/
theorem completed_defects_of_timed_skeletons {W : Type*} (D : OutcomeLaw W) (P : W → Bool)
    (J : ℕ → Type*) (packets : (m : ℕ) → Finset (J m)) (hit : (m : ℕ) → J m → W → Bool)
    (M b r j c : ℕ) {N C A p R q δ cut B : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hA : 0 ≤ A) (hp : 0 ≤ p) (hR : 1 ≤ R)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hCut : 0 ≤ cut)
    (hCard : ∀ m < M, ((packets m).card : ℝ) ≤ (N*C)^m*(R+(m : ℝ))^b)
    (hMass : ∀ m < M, ∀ cert ∈ packets m,
      prob D (hit m cert) ≤
        (p^(r+j)*cut*(q*(1+δ))^(r-c*j))*(p^2*A)^m/(m.factorial : ℝ))
    (hCover : ∀ w ∈ D.outcomes, P w = true → ∃ m < M, ∃ c ∈ packets m, hit m c w = true)
    (hBudget : cut*(R^b*(b.factorial : ℝ)*Real.exp 1 *
      Real.exp (Real.exp 1*(N*C*p^2*A))) ≤ B^j) :
    prob D P ≤ p^(r+j)*B^j*(q*(1+δ))^(r-c*j) := by
  have h := timed_skeleton_family_bound D P J packets hit M b hN hC hA hR
    (show 0 ≤ p^(r+j)*cut*(q*(1+δ))^(r-c*j) by positivity) hCard hMass hCover
  refine h.trans ?_
  calc
    _ = (p^(r+j)*(q*(1+δ))^(r-c*j))*
        (cut*(R^b*(b.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*C*p^2*A)))) := by ring
    _ ≤ (p^(r+j)*(q*(1+δ))^(r-c*j))*B^j :=
      mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by ring

end JSP960.BookJointSurvival

