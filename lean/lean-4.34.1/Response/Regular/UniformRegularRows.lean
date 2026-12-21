module

public import Response.Regular.HardEnergy
public import Response.Regular.UniformSelected
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

/-- Full fixed-point window. The Taylor point is chosen before any
thresholds or any numerical choices in the subset estimate. -/
theorem uniform_regular_rows (C : ℝ) {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k d = Y p k d →
      ∀ (ν : TwoWords (Fin k) d → ℝ) (H : Labels (Fin k) → Labels (Fin k) → ℝ),
      PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
      (∀ a b, H a b = H b a) →
      let K := Fintype.card (Fin k)
      let J := tensor (C:=Fin k) (q p K) p
      let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
      let V := basicSize (squarePrice p H) (rowError H J)
      let W := maskSize (reciprocalRoot K) V
      let M := slotDiscount K d t
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      let m := ((d+1:ℕ):ℝ)
      ∀ a, 0 < fiber centres ν a →
        F a 0 = 1 ∧ 0 < F a 1 ∧
        ∃ z ∈ Set.Ioo (0:ℝ) 1, ∀ (ρ b h u : ℝ) (q₀ n : ℕ),
          0 ≤ ρ → ρ ≤ 1 → 0 ≤ h → 1 ≤ u → q₀+1 = 2*n →
          RegularInput a (bareInput p T a z) b h →
          2*M*exp 1 * exp (-m*(b-(q₀:ℝ)/4*h)) ≤ 1/(K:ℝ)*ρ →
          let N := normFactor (Fin k) q₀ K (160*softCut K/t)
          let s := pairDegree a
          log (F a 1) - deriv (F a) 0 ≤ 256*(K:ℝ)^s *
            (if hardPair a then hardPrice K m (V a) (W a) M ρ b u N q₀ n
            else regularPrice K m (V a) (W a) M ρ b u N q₀ n s) := by
  filter_upwards [uniform_selected C ht hb] with k result
  intro d p win band fp ν H law pos c sym K J T V W M F m a ha
  obtain ⟨r,hm,_,x⟩ := result d p win band fp ν H law pos c sym
  obtain ⟨f,g,z,e,l⟩ := x a ha
  refine ⟨f,g,z,e,?_⟩
  intro ρ b h u q₀ n lo hi hn hu cut good rate N s
  have hz := Set.Ioo_subset_Icc_self e
  refine l.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  split
  next hard => exact hard_energy H r d a hard hz hm lo hi hn hu q₀ n cut good rate
  next => exact regular_energy H r d a hz hm lo hi hn hu q₀ n cut good rate

end Response.Regular
