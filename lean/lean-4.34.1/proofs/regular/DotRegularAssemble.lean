module

public import DotRegularLocator
public import DotRegularHighExterior
@[expose] public section

/-! Once the real model descent is available, the positive outer region
needs only the nearest two degrees below the locator. No contiguity
between different parity classes is assumed. -/
open Real Filter
open scoped Topology Classical
noncomputable section
namespace Response.Regular.DotOuter

/-- Actual-model one-step implication, not a claim of stochastic
domination. Socket admissibility at d and d+2 is the same parity. -/
def PositiveDownTwo : Prop :=
  ∀ (k d : ℕ), 3 ≤ d →
    Tendsto (cdf (d+2) k) (admissible (d+2)) (𝓝 1) →
    Tendsto (cdf d k) (admissible d) (𝓝 1)

def PositiveAnchors : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d < locator k → locator k ≤ d+2 →
    Tendsto (cdf d k) (admissible d) (𝓝 1)

def PositiveLocator : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d = locator k → positiveAt k →
    Tendsto (cdf d k) (admissible d) (𝓝 1)

theorem anchor_sign :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d < locator k → locator k ≤ d+2 →
      ∃ p, warningRoot k d p ∧ 0 < warningRate k d p ∧
        1-1700*(log k/k) ≤ deficit k d ∧ deficit k d ≤ 4 := by
  have L : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have E := (log_ratio (r:=fun k : ℕ => k) tendsto_id).const_mul 850
  rw [mul_zero] at E
  filter_upwards [locator_interval (by norm_num : (0:ℝ)<1/20),window_sign 7,
    uniform_rate 7 (by norm_num),L.eventually (eventually_ge_atTop (1:ℝ)),
    E.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),eventually_ge_atTop (3:ℕ)]
    with k loc root rate lg err hk
  intro d hd below high
  have l : (d:ℝ)+1 ≤ locator k := by exact_mod_cast (show d+1≤locator k by omega)
  have h : (locator k:ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast high
  obtain ⟨m,M⟩ := loc
  unfold deficit at m M
  have lo : (29:ℝ)/20 ≤ deficit k d := by unfold deficit; linarith
  have hi : deficit k d ≤ 71/20 := by unfold deficit; linarith
  have C : |(d:ℝ)-1-2*k*log k| ≤ 7*log k := by
    apply abs_le.mpr
    unfold deficit at lo hi
    exact ⟨by linarith,by linarith⟩
  have C' : |(d:ℝ)-2*k*log k| ≤ 7*log k := by
    apply abs_le.mpr
    unfold deficit at lo hi
    exact ⟨by linarith,by linarith⟩
  obtain ⟨p,r,_⟩ := root d hd C
  change warningRoot k d p at r
  have a := (abs_le.mp (rate d p C' r.1)).1
  have kR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  change 850*(log k/k) < 1/10 at err
  have ps : (0:ℝ) < (k:ℝ)*warningRate k d p := by
    norm_num at a
    linarith
  have s : 0 < warningRate k d p := by
    by_contra! non
    exact (not_le_of_gt ps) (mul_nonpos_of_nonneg_of_nonpos kR.le non)
  exact ⟨p,r,s,by linarith only [lo,show 0 ≤ log k/(k:ℝ) by positivity],hi.trans (by norm_num)⟩

theorem iterate_down (step : PositiveDownTwo) {k d : ℕ} (hd : 3 ≤ d) (t : ℕ) :
    Tendsto (cdf (d+2*t) k) (admissible (d+2*t)) (𝓝 1) →
      Tendsto (cdf d k) (admissible d) (𝓝 1) := by
  induction t generalizing d with
  | zero => simp
  | succ t ih =>
    intro top
    apply step k d hd
    apply ih (d:=d+2) (by omega)
    simpa only [show d+2*(t+1) = d+2+2*t by omega] using top

theorem low_from_anchors (step : PositiveDownTwo) (anchors : PositiveAnchors) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d < locator k →
      Tendsto (cdf d k) (admissible d) (𝓝 1) := by
  filter_upwards [anchors] with k h
  intro d hd b
  let t := (locator k-1-d)/2
  have lt : d+2*t < locator k := by unfold t; omega
  have near : locator k ≤ d+2*t+2 := by unfold t; omega
  exact iterate_down step hd t (h _ (by omega) lt near)

theorem regular_sides_from_anchors
    (step : PositiveDownTwo) (anchors : PositiveAnchors) (inner : PositiveLocator) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      (d < locator k ∨ d = locator k ∧ positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 1)) ∧
      (locator k < d ∨ d = locator k ∧ ¬positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 0)) := by
  filter_upwards [low_from_anchors step anchors,inner,regular_high_exterior,
    negative_locator_direct,boundary_certificate,eventually_ge_atTop (3:ℕ)] with k low pos hi neg cert hk
  intro d hd
  constructor
  · rintro (below|⟨edge,sign⟩)
    · exact low d hd below
    · exact pos d hd edge sign
  · rintro (above|⟨edge,notpos⟩)
    · exact hi d ((cert d hd).2.1 above)
    · obtain ⟨_,_,⟨p,r,_⟩,_⟩ := (cert d hd).2.2 edge
      change warningRoot k d p at r
      have z := r.2.2.2.lt_or_gt.resolve_right (fun b => notpos ⟨p,edge ▸ r,edge ▸ b⟩)
      exact neg d hd edge p r ((rate_sign hk r).2.mp z)

/-- Exactly the arithmetic answer from Response.Regular, kept in a
thin import so auditing the outer argument does not replay every
optional regular research module. -/
def exactAnswer (d : ℕ) : ℕ :=
  if d = locator (chosen d) ∧ ¬positiveAt (chosen d) then chosen d+1 else chosen d

theorem exact_of_sides {K d : ℕ} (hK : 3 ≤ K) (hd : locator K < d)
    (yes : ∀ k ≥ K, d < locator k ∨ (d = locator k ∧ positiveAt k) →
      Tendsto (cdf d k) (admissible d) (𝓝 1))
    (no : ∀ k ≥ K, locator k < d ∨ (d = locator k ∧ ¬positiveAt k) →
      Tendsto (cdf d k) (admissible d) (𝓝 0)) :
    Tendsto (mass d (exactAnswer d)) (admissible d) (𝓝 1) := by
  have hj := chosen_large hd
  obtain ⟨h3,hle⟩ := chosen_spec d
  unfold exactAnswer
  split
  · rename_i edge
    exact adjacent (no _ hj.le (.inr edge))
      (yes _ (by omega) (.inl (hle.trans_lt (locator_step h3))))
  · rename_i safe
    have high := yes (chosen d) hj.le (by
      rcases hle.lt_or_eq with lt | eq
      · exact .inl lt
      · exact .inr ⟨eq,by by_contra hp; exact safe ⟨eq,hp⟩⟩)
    have low := no (chosen d - 1) (by omega) (.inl (below (by omega) (by omega)))
    have add : chosen d - 1 + 1 = chosen d := by omega
    have high' : Tendsto (cdf d (chosen d - 1 + 1)) (admissible d) (𝓝 1) := by
      rw [add]; exact high
    simpa only [add] using adjacent low high'

theorem exact_chromatic_of_anchors (step : PositiveDownTwo) (anchors : PositiveAnchors)
    (inner : PositiveLocator) :
    ∀ᶠ d : ℕ in atTop, Tendsto (mass d (exactAnswer d)) (admissible d) (𝓝 1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (regular_sides_from_anchors step anchors inner)
  let K := max 3 k
  filter_upwards [eventually_gt_atTop (locator K),eventually_ge_atTop (3:ℕ)] with d h hd
  exact exact_of_sides (le_max_left 3 k) h
    (fun j hj => (hk j ((le_max_right 3 k).trans hj) d hd).1)
    (fun j hj => (hk j ((le_max_right 3 k).trans hj) d hd).2)

#print axioms anchor_sign
#print axioms exact_chromatic_of_anchors
end Response.Regular.DotOuter
