module

public import TrueFourCycleFreshShortPhysicalSymmetric
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter NormedSpace
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev OffShortEnd (I : Type*) := (I → ℝ) →L[ℝ] (I → ℝ)

theorem off_fresh_short_basis_symmetry_limit
    (A : ℕ → OffShortEnd I) (E : OffShortEnd I)
    (hLim : Tendsto A atTop (𝓝 E))
    (hA : ∀ k i j, A k (Pi.single j 1) i = A k (Pi.single i 1) j)
    (i j : I) :
    E (Pi.single j 1) i = E (Pi.single i 1) j := by
  have h (a b : I) : Continuous (fun L : OffShortEnd I => L (Pi.single b 1) a) :=
    (continuous_apply a).comp (continuous_id.clm_apply continuous_const)
  have h₁ := ((h i j).tendsto E).comp hLim
  have h₂ := ((h j i).tendsto E).comp hLim
  have he : (fun k : ℕ => A k (Pi.single j 1) i) =
      (fun k : ℕ => A k (Pi.single i 1) j) := funext fun k => hA k i j
  change Tendsto (fun k : ℕ => A k (Pi.single j 1) i) atTop
    (𝓝 (E (Pi.single j 1) i)) at h₁
  change Tendsto (fun k : ℕ => A k (Pi.single i 1) j) atTop
    (𝓝 (E (Pi.single i 1) j)) at h₂
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

theorem off_fresh_short_clm_power_symmetric (A : OffShortEnd I)
    (hA : ∀ i j, A (Pi.single j 1) i = A (Pi.single i 1) j)
    (k : ℕ) (i j : I) :
    (A^k) (Pi.single j 1) i = (A^k) (Pi.single i 1) j := by
  have hPair (u v : I → ℝ) : offFreshShortPairing (A u) v = offFreshShortPairing u (A v) := by
    rw [off_fresh_short_clm_as_matrix A u,off_fresh_short_clm_as_matrix A v]
    exact off_fresh_short_matrix_pairing _ hA u v
  have hPow (m : ℕ) (u : I → ℝ) : (A^m) u = (fun u => A u)^[m] u := by
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        change (A^m) (A u) = (fun u => A u)^[m+1] u
        rw [ih,Function.iterate_succ_apply]
  have h := off_fresh_short_pairing_iterate (fun u => A u) hPair k (Pi.single j 1) (Pi.single i 1)
  rw [←hPow,←hPow] at h
  simpa [offFreshShortPairing,Pi.single_apply] using h

theorem off_fresh_short_clm_exp_symmetric (A : OffShortEnd I)
    (hA : ∀ i j, A (Pi.single j 1) i = A (Pi.single i 1) j)
    (i j : I) :
    (exp A) (Pi.single j 1) i = (exp A) (Pi.single i 1) j := by
  let f (m : ℕ) : OffShortEnd I := ((m.factorial:ℝ)⁻¹) • A^m
  have hF : HasSum f (exp A) := exp_series_hasSum_exp' (𝕂 := ℝ) A
  refine off_fresh_short_basis_symmetry_limit (fun k => ∑ m∈Finset.range k, f m)
    (exp A) hF.tendsto_sum_nat ?_ i j
  intro k a b
  simp only [sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  simp only [f,smul_apply,Pi.smul_apply,
    off_fresh_short_clm_power_symmetric A hA m a b]

end
end JSP960.TrueFourCycle
