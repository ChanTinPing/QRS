module

public import Response.ERLower.SocketProfile
public import Response.ERLower.Limits
@[expose] public section

open Finset Filter Real Response.ER Response.ER.Profile Response.Regular
open scoped Topology
noncomputable section
namespace Response.ERLower

section Finite
variable {V S D A : Type} [Fintype V] [Fintype S] [Fintype D] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq D] [DecidableEq A]

/-- The actual degree profile on the natural numbers, the same carrier across graph sizes. -/
def degreeMass (g : V → D) (deg : D → ℕ) (j : ℕ) : ℝ :=
  ∑ i, if deg i = j then (histogram g i : ℝ) / Fintype.card V else 0

omit [DecidableEq V] in
theorem degreeMass_nonneg (g : V → D) (deg : D → ℕ) (j : ℕ) :
    0 ≤ degreeMass g deg j := by
  unfold degreeMass
  exact sum_nonneg fun i _ => by split <;> positivity

omit [DecidableEq V] in
theorem weighted_degree_sum (g : V → D) (deg : D → ℕ) (f : ℕ → ℝ) :
    HasSum (fun j => degreeMass g deg j * f j)
      (∑ i, (histogram g i : ℝ) / Fintype.card V * f (deg i)) := by
  let term : D → ℕ → ℝ := fun i j =>
    (if deg i = j then (histogram g i : ℝ) / Fintype.card V else 0) * f j
  have hs (i : D) : HasSum (term i)
      ((histogram g i : ℝ) / Fintype.card V * f (deg i)) := by
    apply (hasSum_ite_eq (deg i) ((histogram g i : ℝ) / Fintype.card V * f (deg i))).congr_fun
    intro j
    by_cases h : j = deg i
    · subst j
      simp [term]
    · simp [term,h,Ne.symm h]
  apply (hasSum_sum (s := univ) (fun i _ => hs i)).congr_fun
  intro j
  simp only [degreeMass, sum_mul, term]

theorem degreeMass_total (g : V → D) (deg : D → ℕ) (hn : 0 < Fintype.card V) :
    HasSum (degreeMass g deg) 1 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := weighted_degree_sum g deg (fun _ => 1)
  rw [show (∑ i, (histogram g i : ℝ) / Fintype.card V * (1 : ℝ)) = 1 by
    simp only [mul_one, ← sum_div, ← Nat.cast_sum, Profile.total,
      div_self hc]] at hs
  simpa only [mul_one] using hs

omit [DecidableEq S] in
theorem degreeMass_socket_total (g : V → D) (deg : D → ℕ) (v : S → V)
    (hd : histogram v = deg ∘ g) :
    HasSum (fun j => degreeMass g deg j * (j : ℝ))
      ((Fintype.card S : ℝ) / Fintype.card V) := by
  have hsum : (∑ i, (histogram g i : ℝ) * deg i) = Fintype.card S := by
    rw [← by_groups g (fun i => (deg i : ℝ))]
    have h : (∑ x : V, deg (g x)) = Fintype.card S := by
      rw [← Profile.total v]
      simp only [hd, Function.comp_apply]
    exact_mod_cast h
  have hs := weighted_degree_sum g deg (fun j => (j : ℝ))
  simpa only [div_mul_eq_mul_div, ← sum_div, hsum] using hs

omit [DecidableEq A] in
theorem degreeMass_lines (g : V → D) (deg : D → ℕ) (q : D → Probe.Law A)
    (Q : ℕ → Probe.Law A) (hQ : ∀ i, Q (deg i) = q i) :
    HasSum (fun j => degreeMass g deg j * entropy (Q j))
      (lines g q / Fintype.card V) := by
  simpa only [hQ,lines,div_mul_eq_mul_div, ← sum_div] using
    (weighted_degree_sum g deg (fun j => entropy (Q j)))

omit [DecidableEq S] in
theorem degreeMass_socket_coordinate (g : V → D) (deg : D → ℕ) (v : S → V)
    (hd : histogram v = deg ∘ g) (a : V → A) (q : D → Probe.Law A)
    (Q : ℕ → Probe.Law A) (p : Probe.Law A)
    (hQ : ∀ i, Q (deg i) = q i) (hq : Joint g a q)
    (ht : Typical S p (histogram (a ∘ v))) (b : A) :
    HasSum (fun j => (degreeMass g deg j * (j : ℝ)) * (Q j).w b)
      ((Fintype.card S : ℝ) / Fintype.card V * p.w b) := by
  have h := weighted_degree_sum g deg (fun j => (j : ℝ) * (Q j).w b)
  simp only [hQ] at h
  have he : (∑ i, (histogram g i : ℝ) / Fintype.card V * (↑(deg i) * (q i).w b)) =
       ((Fintype.card S : ℝ) / Fintype.card V * p.w b) := by
    calc
      _ = (∑ i, (deg i : ℝ) * histogram g i * (q i).w b) / Fintype.card V := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [← socket_histogram g deg v hd a q hq b, ht b]
        ring
  rw [he] at h
  simpa only [mul_assoc] using h

omit [DecidableEq D] [DecidableEq A] in
/-- Inactive degree labels may be assigned an arbitrary law. The injective
dictionary ensures there is only one law at each represented degree. -/
theorem extend_degree_laws (deg : D → ℕ) (hdeg : Function.Injective deg)
    (q : D → Probe.Law A) (base : Probe.Law A) :
    ∃ Q : ℕ → Probe.Law A, ∀ i, Q (deg i) = q i := by
  classical
  let Q : ℕ → Probe.Law A := fun j =>
    if e : ∃ i, deg i = j then q (Classical.choose e) else base
  refine ⟨Q,fun i => ?_⟩
  have e : ∃ t, deg t = deg i := ⟨i,rfl⟩
  simp only [Q,dite_eq_left e]
  rw [hdeg (Classical.choose_spec e)]

end Finite

section Limit
variable {A : Type} [Fintype A]

theorem poisson_entropy_limit {d : ℝ} (hd : 0 ≤ d) {ρ : ℕ → ℕ → ℝ}
    {Q : ℕ → ℕ → Probe.Law A} {q : ℕ → Probe.Law A}
    (hn : ∀ i j, 0 ≤ ρ i j) (hs : ∀ i, HasSum (ρ i) 1)
    (hρ : ∀ j, Tendsto (fun i => ρ i j) atTop (𝓝 (poissonMass d j)))
    (hq : ∀ j a, Tendsto (fun i => (Q i j).w a) atTop (𝓝 ((q j).w a))) :
    Tendsto (fun i => ∑' j, ρ i j * entropy (Q i j)) atTop
      (𝓝 (∑' j, poissonMass d j * entropy (q j))) := by
  apply weighted_profile_limit (B := Fintype.card A) (by positivity) hn
    (fun j => by unfold poissonMass; positivity) hs (mass_total hd) tendsto_const_nhds hρ
  · exact fun j => entropy_tendsto (hq j)
  · exact fun i j => entropy_bound (Q i j)

theorem poisson_socket_limit {d : ℝ} (hd : 0 ≤ d) {ρ : ℕ → ℕ → ℝ}
    {D : ℕ → ℝ} {Q : ℕ → ℕ → Probe.Law A} {q : ℕ → Probe.Law A}
    (hn : ∀ i j, 0 ≤ ρ i j) (hs : ∀ i, HasSum (fun j => ρ i j * (j : ℝ)) (D i))
    (hD : Tendsto D atTop (𝓝 d))
    (hρ : ∀ j, Tendsto (fun i => ρ i j) atTop (𝓝 (poissonMass d j)))
    (hq : ∀ j a, Tendsto (fun i => (Q i j).w a) atTop (𝓝 ((q j).w a))) (b : A) :
    Tendsto (fun i => ∑' j, (ρ i j * (j : ℝ)) * (Q i j).w b) atTop
      (𝓝 (∑' j, (poissonMass d j * (j : ℝ)) * (q j).w b)) := by
  apply weighted_profile_limit (B := 1) (by positivity)
    (fun i j => mul_nonneg (hn i j) (Nat.cast_nonneg j))
    (fun j => by unfold poissonMass; positivity) hs (mass_mean hd) hD
    (fun j => (hρ j).mul_const (j : ℝ)) (fun j => hq j b)
  intro i j
  rw [Real.norm_eq_abs,abs_of_nonneg ((Q i j).nonneg b)]
  exact law_weight_le_one (Q i j) b

end Limit
end Response.ERLower

#print axioms Response.ERLower.degreeMass_socket_coordinate
#print axioms Response.ERLower.poisson_socket_limit
