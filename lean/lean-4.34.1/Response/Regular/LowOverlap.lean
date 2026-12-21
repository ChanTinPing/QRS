module

public import Response.Regular.MixedCharge
public import Response.Regular.ExceptionalCriterion
public import Response.Regular.UniformWildRows
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

/-- Warning II, low-overlap uniqueness for two entire valid labelled stars. -/
def LowOverlap (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    (∀ i j : C, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
    let K := tensor (C:=C) (q p (Fintype.card C)) p
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (productTable K (pairPort p) a b) →
    ν = pairedLaw p

theorem uniform_low_overlap (C : ℝ) {η : ℝ} (he : 0 < η) (tiny : η ≤ 1/10^22) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → LowOverlap (Fin k) n p η := by
  let t : ℝ := 1/10^20
  have ht : 0 < t := by unfold t; norm_num
  have hb : t ≤ 1/2 := by unfold t; norm_num
  filter_upwards [uniform_exceptional C he (by linarith) ht hb (le_refl 20000000),
    uniform_wild_rows C tiny ht (le_refl t),uniform_selected C ht hb,uniform_fine_balance C,
    uniform_scale_data C,(log_grows (show Tendsto (fun i : ℕ => i) atTop atTop
      from tendsto_id)).eventually (eventually_ge_atTop (2*(log (1000000000:ℝ)+1)))]
    with k result wild test fine scale hl
  intro d p win band fp ν H law pos c sym cut J feasible
  refine result d p win band fp ν H law pos c sym cut feasible ?_
  intro a ha soft irr
  have mask : ∀ i j, fiber centres ν (some i,some j) ≤ η/((k:ℝ)-1) := by simpa using cut
  obtain ⟨light,price⟩ := wild d p win band fp ν H law pos c sym mask a ha soft
  have dark : ¬ LightMixed (out H) (Fintype.card (Fin k)) := by
    obtain ⟨x,hx,e⟩ := irr
    exact fun l => e (light l x hx)
  obtain ⟨s,_,r,_⟩ := test d p win band fp ν H law pos c sym
  obtain ⟨_,hp,hh,small,_⟩ := s
  have h := mixed_charge law pos c hp hh small
    (by rw [Fintype.card_fin]; exact fine d p win band fp)
    r.1 r.2.1 r.2.2.1 (scale d p win band)
    (by rw [Fintype.card_fin]; exact hl) dark
  have w := price.trans h
  have e0 : 0 ≤ rowError H J a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have u : softRow a = 1 := by simp [softRow,soft]
  rw [u,mul_one]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) w) ?_
  unfold maskSize basicSize remainderScale reciprocalRoot
  positivity

end Response.Regular
