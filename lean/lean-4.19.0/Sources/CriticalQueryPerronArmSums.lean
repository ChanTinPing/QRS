module

public import CriticalQueryPrivateOccWalk
public import CriticalQueryHostBranchSurvival
@[expose] public section

/-!
# Per-leg payoff in the positive three-mark sum
After choosing the geometry, every ordinary leg pays at most
4ν^s. The uncontaminated mixed arm uses the actual host's triple
codegree row sum, leading to ΔB/N. Distinctness of the other two
terminal labels need not be conditioned: the repeated payoff is zero.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem perron_value_along_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (φ : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x) (s : ℕ) (x : V) :
    (∑ w : Path V s, walkWeight G p s x w*φ (terminalLabel s x w))=ν^s*φ x := by
  rw [walk_payoff_eq_iterate]
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    change p*(∑ z∈neighbors G x, (hostStep G p)^[s] φ z) = _
    simp only [ih,← mul_sum]
    have he := hφ x
    unfold hostStep at he
    rw [show p*(ν^s*(∑ z∈neighbors G x,φ z)) =
      ν^s*(p*(∑ z∈neighbors G x,φ z)) by ring,he,pow_succ]
    ring

omit [DecidableEq V] in
theorem private_walk_mass_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν : ℝ) (hp : 0≤p) (hν : 0≤ν) (φ : V→ℝ) (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (h0 : ∀ x, 1/2≤φ x) (h2 : ∀ x, φ x≤2) (s : ℕ) (x : V) :
    ∑ w : Path V s, walkWeight G p s x w ≤ 4*ν^s := by
  have he := sum_le_sum (s := (univ : Finset (Path V s))) (fun w _ =>
    mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*φ (terminalLabel s x w) by linarith [h0 (terminalLabel s x w)])
      (walkWeight_nonneg G p hp s x w))
  simp only [mul_one] at he
  have hrew : (∑ w : Path V s, walkWeight G p s x w*(2*φ (terminalLabel s x w))) =
      2*(∑ w : Path V s, walkWeight G p s x w*φ (terminalLabel s x w)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hrew,perron_value_along_walk G p ν φ hφ] at he
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left (h2 x) (pow_nonneg hν s)])

theorem thirdCodegree_rotate (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    thirdCodegree G x y z = thirdCodegree G y z x := by
  unfold thirdCodegree
  have h : x≠y ∧ x≠z ∧ y≠z ↔ y≠z ∧ y≠x ∧ z≠x := by
    constructor
    · rintro ⟨ha,hb,hc⟩; exact ⟨hc,ha.symm,hb.symm⟩
    · rintro ⟨ha,hb,hc⟩; exact ⟨hb.symm,hc.symm,ha⟩
  by_cases he : x≠y ∧ x≠z ∧ y≠z
  · rw [ite_eq_left he,ite_eq_left (h.mp he)]
    congr 2
    ext w
    simp only [hostHits,neighbors,mem_filter,mem_inter,mem_univ,true_and]
    tauto
  · rw [ite_eq_right he,ite_eq_right (fun hh => he (h.mpr hh))]

/-- The untouched long leg may correspond to any of the three marks. The
other two exact labels are allowed to be equal in the ambient summation;
that case pays zero rather than defeating the codegree bound. -/
theorem private_mixed_first_mark (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ν ω : ℝ) (φ : V→ℝ) (hφpos : 0<hostDot φ φ) (hν : 0≤ν) (hω : 0≤ω)
    (hφ : ∀ x, hostStep G p φ x=ν*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (hφ0 : ∀ x, 0≤φ x) (hφ2 : ∀ x, φ x≤2)
    (N Δ B : ℝ) (hN : 0<N) (hnorm : N≤hostDot φ φ) (hΔ : 0≤Δ) (hB0 : 0≤B)
    (hdeg : ∀ z, degreeReal G z≤Δ) (hB : ∀ x y, codegreeOff G x y≤B)
    (s : ℕ) (hmix : ω^s≤ν^s/N) (a y z : V) :
    (∑ w : Path V s, walkWeight G p s a w * thirdCodegree G (terminalLabel s a w) y z) ≤
      (5*ν^s/N)*Δ*B := by
  simp_rw [thirdCodegree_rotate G (terminalLabel s a _) y z]
  by_cases he : y=z
  · subst z
    simp [thirdCodegree]
    positivity
  · exact mixed_private_path_triple G p ν ω φ hφpos hν hω hφ hcontract hφ0 hφ2
      N Δ B hN hnorm hΔ hdeg s hmix a y z he (hB y z)

#print axioms private_walk_mass_le
#print axioms private_mixed_first_mark
end
end JSP960.CriticalQuery.FixedSample
