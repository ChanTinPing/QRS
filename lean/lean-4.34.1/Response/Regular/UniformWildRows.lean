module

public import Response.Regular.ReferenceRegular
public import Response.Regular.SharpActual
public import Response.Regular.RawMixedProfile
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_wild_rows (C : ℝ) {η t : ℝ} (tiny : η ≤ 1/10^22)
    (ht : 0 < t) (hb : t ≤ 1/10^20) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k d = Y p k d →
      ∀ (ν : TwoWords (Fin k) d → ℝ) (H : Labels (Fin k) → Labels (Fin k) → ℝ),
      PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
      (∀ a b, H a b = H b a) →
      (∀ i j, fiber centres ν (some i,some j) ≤ η/((k:ℝ)-1)) →
      let K := Fintype.card (Fin k)
      let J := tensor (C:=Fin k) (q p K) p
      let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      ∀ a, 0 < fiber centres ν a → hardPair a = false →
        (LightMixed (out H) K → ∀ x ∈ Set.Icc (0:ℝ) 1, RegularInput a (bareInput p T a x)
          ((1-1/1000000)/(K:ℝ)) ((1/10^9)/(K:ℝ))) ∧
        log (F a 1) - deriv (F a) 0 ≤ (1/10^12)*log K := by
  have hb' : t ≤ 1/2 := by linarith
  filter_upwards [uniform_selected C ht hb',uniform_fine_balance C,uniform_wild_log C ht hb']
    with k result balance endpointB
  intro d p win band fp ν H law pos c sym cut K J T F a ha soft
  obtain ⟨s,_,r,_⟩ := result d p win band fp ν H law pos c sym
  have fine : FineBalance (Fintype.card (Fin k)) d p := by
    rw [Fintype.card_fin]; exact balance d p win band fp
  obtain ⟨m,n,l⟩ := sharp_actual law pos tiny (by simpa using cut)
    s.2.1 s.2.2.1 s.2.2.2.1 fine r.1 r.2.1 r.2.2.1
  have g := raw_mixed_profile ht hb fine s r m a soft
  obtain ⟨hk,hp,hh,small,hq,_,nt,norm,_⟩ := s
  obtain ⟨_,er,ec,_,supp,_⟩ := r
  have h : 0 < (Fintype.card (Fin k):ℝ) := by linarith
  have pg (x) : 0 ≤ letterBase p a x*T a x :=
    mul_nonneg (mul_nonneg (supp.jp a x) (supp.mp x).le) (nt a x)
  constructor
  · intro light x hx
    exact regular_segment a T (reference_regular fine hp hh small n l a)
      (profile_regular h g pg (norm a) light) hx
  · apply endpointB d p win band fp ν H law pos c sym a ha
    have e : bareInput p T a 1 = fun x => letterBase p a x*T a x := by
      funext x
      change letterBase p a x + 1*(letterBase p a x*(T a x-1)) = _
      ring
    rw [e]
    have w : portMass p (none : Option (Fin k)) ≤ (1/2+1/10^16)/Fintype.card (Fin k) :=
      by simpa only [portMass,plantedLetter,rowScale,mul_one] using fine.wild
    exact profile_wild g (out_nn supp.hx) ((ec none).trans_le w)
      ((er none).trans_le w)

end Response.Regular
