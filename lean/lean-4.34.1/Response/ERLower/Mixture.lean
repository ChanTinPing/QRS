module

public import Response.ERLower.PoissonProfile
public import Response.ERLower.PairUpper
@[expose] public section

open Finset Filter Real Response.ER Response.ER.Profile Response.Overlap
open scoped Topology
noncomputable section
namespace Response.ERLower

section Limits
variable {A : Type} [Fintype A] {d : ℝ} {ρ : ℕ → ℕ → ℝ}
    {D : ℕ → ℝ} {Q : ℕ → ℕ → Probe.Law A} {q : ℕ → Probe.Law A}

/-- Physical socket coordinate limits force the limiting size-biased mixture;
the identity is not an additional assumption on a selected limit. -/
theorem socket_mixture (hd : 0 ≤ d) {P : ℕ → Probe.Law A} {p : Probe.Law A}
    (hn : ∀ i j, 0 ≤ ρ i j) (hs : ∀ i, HasSum (fun j => ρ i j * (j : ℝ)) (D i))
    (hD : Tendsto D atTop (𝓝 d))
    (hρ : ∀ j, Tendsto (fun i => ρ i j) atTop (𝓝 (poissonMass d j)))
    (hq : ∀ j a, Tendsto (fun i => (Q i j).w a) atTop (𝓝 ((q j).w a)))
    (hP : ∀ a, Tendsto (fun i => (P i).w a) atTop (𝓝 (p.w a)))
    (hfinite : ∀ i a, HasSum (fun j => (ρ i j * (j : ℝ)) * (Q i j).w a) (D i * (P i).w a))
    (a : A) :
    HasSum (fun j => (poissonMass d j * (j : ℝ)) * (q j).w a) (d * p.w a) := by
  have hf : (fun i => ∑' j, (ρ i j * (j : ℝ)) * (Q i j).w a) =
        (fun i => D i * (P i).w a) := funext fun i => (hfinite i a).tsum_eq
  have he := poisson_socket_limit hd hn hs hD hρ hq a
  rw [hf] at he
  have hz := tendsto_nhds_unique he (hD.mul (hP a))
  rw [← hz]
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (mass_mean hd).summable
  · intro j
    have hv : 0 ≤ poissonMass d j := by unfold poissonMass; positivity
    exact mul_nonneg (mul_nonneg hv (Nat.cast_nonneg j)) ((q j).nonneg a)
  · intro j
    have hv : 0 ≤ poissonMass d j := by unfold poissonMass; positivity
    exact mul_le_of_le_one_right (mul_nonneg hv (Nat.cast_nonneg j))
      (law_weight_le_one (q j) a)

end Limits

section Balance
variable {C : Type} [Fintype C] {k d : ℝ}
    {q : ℕ → Probe.Law (C × C)} {p : Probe.Law (C × C)}

/-- Both socket margins follow from the matching field's exact size-biased
mixture as soon as the two vertex margins are balanced at every degree. -/
theorem bistochastic_of_mixture (hd : 0 < d) (hk : 0 < k)
    (hmix : ∀ a, HasSum (fun j => (poissonMass d j * (j : ℝ)) * (q j).w a) (d * p.w a))
    (hr : ∀ j a, ∑ b, (q j).w (a,b) = 1/k)
    (hc : ∀ j b, ∑ a, (q j).w (a,b) = 1/k) :
    Bistochastic (fun a b => k * p.w (a,b)) := by
  have oneRow (f : C → C × C) (h : ∀ j, ∑ a, (q j).w (f a) = 1/k) :
      ∑ a, k * p.w (f a) = 1 := by
    have hs : HasSum (fun j => ∑ a, (poissonMass d j * (j : ℝ)) * (q j).w (f a))
        (∑ a, d * p.w (f a)) := hasSum_sum (s := univ) (fun a _ => hmix (f a))
    simp only [← mul_sum,h] at hs
    have he := hs.unique ((mass_mean hd.le).mul_right (1/k))
    rw [← mul_sum, (mul_left_cancel₀ hd.ne' he)]
    field_simp
  exact ⟨fun a b => mul_nonneg hk.le (p.nonneg (a,b)),
    fun a => oneRow (fun b => (a,b)) (fun j => hr j a),
    fun b => oneRow (fun a => (a,b)) (fun j => hc j b)⟩

/-- Convert the physical, unnormalized socket mixture to the overlap scale
used by the analytic mixed bound. -/
theorem normalized_mixture (hd : 0 < d)
    (hmix : ∀ a, HasSum (fun j => (poissonMass d j * (j : ℝ)) * (q j).w a) (d * p.w a))
    (a b : C) :
    HasSum (fun j => poissonMass d j * ((j : ℝ)/d * (k * (q j).w (a,b))))
      (k * p.w (a,b)) := by
  have h := (hmix (a,b)).mul_left (k / d)
  have he : k / d * (d * p.w (a,b)) = k * p.w (a,b) := by field_simp
  rw [he] at h
  apply h.congr_fun
  intro j
  ring

end Balance

section Stable
variable {C : Type} [Fintype C] {k d δ : ℝ}
    {P : ℕ → Probe.Law (C × C)} {p : Probe.Law (C × C)}

/-- Kept separate from the assertion that the finite warning extension passes the cut. -/
def Mixed (k δ : ℝ) (p : Probe.Law (C × C)) : Prop :=
  (∃ a b, δ ≤ k * p.w (a,b)) ∧ (∃ a, ∀ b, k * p.w (a,b) ≤ 1 - δ)

theorem mixed_closed (h : ∀ a, Tendsto (fun i => (P i).w a) atTop (𝓝 (p.w a)))
    (hcut : ∀ i, Mixed k δ (P i)) : Mixed k δ p := by
  constructor
  · by_contra! hfalse
    have hh (a : C) (b : C) : ∀ᶠ i in atTop, k * (P i).w (a,b) < δ :=
      ((h (a,b)).const_mul k).eventually (gt_mem_nhds (hfalse a b))
    have hv : ∀ᶠ i in atTop, ∀ x : C × C, k * (P i).w x < δ :=
      Filter.eventually_all.mpr (fun x => hh x.1 x.2)
    obtain ⟨i,hi⟩ := hv.exists
    obtain ⟨a,b,hz⟩ := (hcut i).1
    exact (hi (a,b)).not_ge hz
  · by_contra! hfalse
    choose b hb using hfalse
    have hv : ∀ᶠ i in atTop, ∀ a : C, 1 - δ < k * (P i).w (a,b a) :=
      Filter.eventually_all.mpr (fun a => ((h (a,b a)).const_mul k).eventually (lt_mem_nhds (hb a)))
    obtain ⟨i,hi⟩ := hv.exists
    obtain ⟨a,ha⟩ := (hcut i).2
    exact (hi a).not_ge (ha (b a))

end Stable
end Response.ERLower

#print axioms Response.ERLower.socket_mixture
#print axioms Response.ERLower.bistochastic_of_mixture
#print axioms Response.ERLower.mixed_closed
