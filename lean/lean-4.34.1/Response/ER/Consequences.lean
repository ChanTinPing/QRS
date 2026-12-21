module

public import Response.ER.Adjacent
public import Response.ER.FixedLaw
public import Response.ER.PairCounts
@[expose] public section
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Response.ER

/-- The density lies between consecutive thresholds or right on the lower one.
In the equality case k colours fail with high probability. -/
def location (d : ℝ) (k : ℕ) :=
  threshold (k+1) ≤ d ∧ d < threshold (k+2) ∧
  (threshold (k+1) < d →
    Tendsto (fun n => coloursBetween (k+1) (k+2) n d) atTop (𝓝 1)) ∧
  (threshold (k+1) = d →
    Tendsto (fun n => coloursBetween k (k+2) n d) atTop (𝓝 1))

theorem one_or_two (h : largeColourThreshold) :
    ∀ᶠ d : ℝ in atTop, ∃ k, location d k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventual_step.and h)
  filter_upwards [eventually_ge_atTop (threshold (K+1)),eventually_ge_atTop 0] with d h₀ hd
  have hx : ∃ i : ℕ, d < threshold (K+i+1) := by
    obtain ⟨i,hi⟩ := exists_nat_gt d
    exact ⟨i,(hi.trans_le (by exact_mod_cast (by omega : i ≤ K+i+1))).trans
      (hK _ (by omega : K ≤ K+i+1)).1.1⟩
  classical
  have hu := Nat.find_spec hx
  have hn : 0 < Nat.find hx := by
    by_contra! hh
    rw [show Nat.find hx = 0 by omega,Nat.add_zero] at hu
    exact hu.not_ge h₀
  let k := K+(Nat.find hx-1)
  have hk : K ≤ k := by unfold k; omega
  have h₁ : threshold (k+1) ≤ d :=
    le_of_not_gt (Nat.find_min hx (show Nat.find hx-1 < Nat.find hx by omega))
  have h₂ : d < threshold (k+2) := by
    rwa [show k+2 = K+Nat.find hx+1 by unfold k; omega]
  have ha := hK k hk
  have hb := hK (k+1) (by omega)
  have hc := hK (k+2) (by omega)
  exact ⟨k,h₁,h₂,fun h' => between (by omega) hd hb.2 hc.2 h' h₂,
    fun _ => between (by omega) hd ha.2 hc.2 (ha.1.2.trans_le h₁) h₂⟩

def fixedSides (k : ℕ) :=
  ∀ d : ℝ, 0 ≤ d →
    (d < threshold k → Tendsto (fun n => Fixed.chance k n d) atTop (𝓝 1)) ∧
    (threshold k < d → Tendsto (fun n => Fixed.chance k n d) atTop (𝓝 0))

theorem fixed_transfer (h : largeColourThreshold) :
    ∀ᶠ k : ℕ in atTop, fixedSides k := by
  filter_upwards [eventual_step,h] with k hk hs
  intro d hd
  constructor
  · intro ht
    obtain ⟨b,hb,he⟩ := exists_between ht
    exact Fixed.below hd hb ((hs b (hd.trans hb.le)).1 he)
  intro ht
  obtain ⟨b,hb,he⟩ := exists_between ht
  have h₀ := (Nat.cast_nonneg k).trans (hk.1.trans hb).le
  exact Fixed.above h₀ he ((hs b h₀).2 hb)

theorem consequences
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Set.Icc (left k) (right k), 0 < score k d → PairCounts k d) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
    (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  have h₀ := threshold_of_pair_counts h
  exact ⟨h₀,fixed_transfer h₀,one_or_two h₀⟩
end Response.ER
