module

public import Response.Regular.LocatorBound
public import Response.Regular.Window
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def warningRoot (k d : ℕ) (p : ℝ) : Prop :=
  p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧
  0 < Z p k (d-1) ∧ (1-k*p) = Y p k (d-1) / Z p k (d-1) ∧
  Z p k d ^ 2 ≠ q p k ^ d

def positiveAt (k : ℕ) : Prop :=
  ∃ p, warningRoot k (locator k) p ∧ q p k ^ locator k < Z p k (locator k) ^ 2

theorem rate_sign {k d : ℕ} {p : ℝ} (hk : 3 ≤ k) (g : warningRoot k d p) :
    (q p k ^ d < Z p k d ^ 2 ↔ 0 < warningRate k d p) ∧
    (Z p k d ^ 2 < q p k ^ d ↔ warningRate k d p < 0) := by
  have h : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : 0 < (k:ℝ) := by linarith
  have b : 0 < (k:ℝ)-1 := by linarith
  obtain ⟨l,u⟩ := g.1
  unfold endpoint at l u
  rw [div_le_iff₀ a] at l
  rw [le_div_iff₀ a] at u
  have m : 3/5/((k:ℝ)-1) < 1 := by field_simp; linarith
  have n : 0 ≤ 2/5/((k:ℝ)-1) := by positivity
  have hp : 0 ≤ p := by nlinarith
  have cap : k*p ≤ 1 := by linarith
  have hl : p < 1 := by nlinarith
  have z := Z_positive (d:=d) (by omega : 1 ≤ k) hp hl cap
  have c : 0 < q p k := by unfold q; nlinarith
  have eq : log (Z p k d ^ 2) - log (q p k ^ d) = 2*warningRate k d p := by
    rw [log_pow,log_pow]
    unfold warningRate
    push_cast
    ring
  constructor
  · rw [← log_lt_log_iff (pow_pos c d) (pow_pos z 2)]
    exact ⟨by intro; linarith, by intro; linarith⟩
  · rw [← log_lt_log_iff (pow_pos z 2) (pow_pos c d)]
    exact ⟨by intro; linarith, by intro; linarith⟩

theorem boundary_certificate :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      (d < locator k → 29/20 ≤ deficit k d) ∧
      (locator k < d → deficit k d ≤ 11/20) ∧
      (d = locator k →
        9/20 ≤ deficit k d ∧ deficit k d ≤ 31/20 ∧
        (∃! p, warningRoot k d p) ∧
        ∀ p, warningRoot k d p →
          |k*warningRate k d p - (deficit k d-1)/2| ≤ 850*(log k/k)) := by
  filter_upwards [locator_interval (by norm_num : (0:ℝ) < 1/20),
    window_sign 7, uniform_rate 7 (by norm_num), eventually_ge_atTop 3] with k l w u g
  intro d hd
  obtain ⟨a,b⟩ := l
  unfold deficit at a b
  refine ⟨?_,?_,?_⟩
  · intro e
    have h : (d:ℝ)+1 ≤ locator k := by exact_mod_cast (show d+1 ≤ locator k by omega)
    unfold deficit
    linarith
  · intro e
    have h : (locator k:ℝ)+1 ≤ d := by exact_mod_cast (show locator k+1 ≤ d by omega)
    unfold deficit
    linarith
  · rintro rfl
    have h : 3 ≤ (k:ℝ) := by exact_mod_cast g
    have t : 1/2 ≤ log k := by
      have v : (k:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; field_simp; linarith
      linarith [one_sub_inv_le_log_of_pos (by linarith : 0 < (k:ℝ))]
    refine ⟨by unfold deficit; linarith,by unfold deficit; linarith,?_,?_⟩
    · exact w _ hd (abs_le.mpr ⟨by linarith,by linarith⟩)
    · intro p r
      have v := u _ p (abs_le.mpr ⟨by linarith,by linarith⟩) r.1
      norm_num at v
      exact v

end Response.Regular
