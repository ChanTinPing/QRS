module

public import Response.Regular.ScalePrice
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_regular_local (C : ℝ) {t A : ℝ} (ha : 1 ≤ A) (ht : 0 < t) (hb : t ≤ 1/2) :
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
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      let z := reciprocalRoot K
      ∀ a, 0 < fiber centres ν a →
        (∀ x ∈ Set.Icc (0:ℝ) 1, RegularInput a (bareInput p T a x)
          ((1-1/1000000)/(k:ℝ)) ((1/10^9)/(k:ℝ))) →
        log (F a 1) - deriv (F a) 0 ≤
          remainderScale A K*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2) := by
  filter_upwards [uniform_regular_rows C ht hb,uniform_scales C ht] with k result rates
  intro d p win band fp ν H law pos c sym K J T V W F z a h good
  obtain ⟨_,_,x,hx,bound⟩ := result d p win band fp ν H law pos c sym a h
  let M := slotDiscount K d t
  let N := normFactor (Fin k) 127 K (160*softCut K/t)
  have eq : K = k := Fintype.card_fin k
  have r : RegularScales K ((d+1:ℕ):ℝ) M N := by
    unfold M N; rw [eq]; exact rates d win
  have b := good x (Set.Ioo_subset_Icc_self hx)
  have g : RegularInput a (bareInput p T a x)
      ((1-1/1000000)/(K:ℝ)) ((1/10^9)/(K:ℝ)) := by rw [eq]; exact b
  have h' : 1 ≤ (K:ℝ) := by linarith [r.large]
  have u : 1 ≤ √(K:ℝ) := by simpa using sqrt_le_sqrt h'
  have v (i) : 0 ≤ V i := sqrt_nonneg _
  have w : 0 ≤ W a := add_nonneg (add_nonneg (add_nonneg (v _) (v _)) (v _))
    (mul_nonneg (root_scale h').1.le (v _))
  exact (bound _ _ _ _ 127 64 r.low r.high (by positivity : 0 ≤ (1/10^9)/(K:ℝ)) u
    (by decide) g r.rate).trans (scale_price a r (v a) w ha)

end Response.Regular
