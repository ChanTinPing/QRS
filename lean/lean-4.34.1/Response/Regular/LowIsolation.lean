module

public import Response.Regular.LowRobust
@[expose] public section

open Real Finset Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular.Low
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p η : ℝ} (g : FixedInput C n p)

include g in
theorem unique (lo : LowOverlap C n p η) (l : Probe.Law (TwoWords C n))
    (c : Coupling p l.w) (sym : ∀ a b, (inducedLaw wordPorts l).w (a,b) =
      (inducedLaw wordPorts l).w (b,a))
    (cut : ∀ i j : C, fiber centres l.w (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) :
    2*rate (Fintype.card C) (n+1) p ≤ exponent l → l.w = pairedLaw p := by
  let H := fun a b => (inducedLaw wordPorts l).w (a,b)
  have law : PortLaw l.w wordPorts H := induced_ports wordPorts l
  have a := pair_cost g law l.total
  have b := port_cost g law l.total sym
  have eq : ent (Function.uncurry H) = entropy (inducedLaw wordPorts l) := rfl
  have eq' : ent l.w = entropy l := rfl
  rw [eq'] at a
  rw [eq] at b
  intro e
  apply lo _ _ law l.nonneg c sym cut
  unfold reference at b
  rw [a,b]
  unfold exponent rate at e
  linarith only [e]

include g in
theorem isolated (lo : LowOverlap C n p η) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ l : Probe.Law (TwoWords C n),
      approximate p t l Prod.fst → approximate p t l Prod.snd →
      (∀ a b, (inducedLaw wordPorts l).w (a,b) = (inducedLaw wordPorts l).w (b,a)) →
      (∀ i j : C, fiber centres l.w (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
      (¬ ∀ x, |l.w x - pairedLaw p x| ≤ ε) → exponent l ≤ 2*rate (Fintype.card C) (n+1) p - r := by
  by_contra! h
  have bad (i : ℕ) := h (1/((i:ℝ)+1)) (by positivity)
  choose t pos small l a b sym cap far lose using bad
  obtain ⟨μ,φ,m,z⟩ := law_subsequence l
  have ht : Tendsto t atTop (𝓝 0) := squeeze_zero (fun i => (pos i).le)
    small tendsto_one_div_add_atTop_nhds_zero_nat
  have c : Coupling p μ.w := fun w =>
    ⟨marginal_limit (l:=l ∘ φ) (ht.comp m.tendsto_atTop) z Prod.fst (fun i => a (φ i)) w,
     marginal_limit (l:=l ∘ φ) (ht.comp m.tendsto_atTop) z Prod.snd (fun i => b (φ i)) w⟩
  have y := induced_limit (l:=l ∘ φ) z wordPorts
  have e := unique g lo μ c (fun i j =>
    tendsto_nhds_unique_of_eventuallyEq (y (i,j)) (y (j,i))
      (Eventually.of_forall fun s => sym (φ s) i j))
    (fun i j => le_of_tendsto (fiber_limit (l:=l ∘ φ) z centres (some i,some j))
      (Eventually.of_forall fun s => cap (φ s) i j))
  have lim : Tendsto (fun i => exponent (l (φ i))) atTop (𝓝 (exponent μ)) :=
    (entropy_limit (l:=l ∘ φ) z).sub ((entropy_limit
      (l:=fun i => inducedLaw wordPorts (l (φ i))) y).const_mul _)
  have r : Tendsto (fun j => 1/((φ j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop
  have eq := e (by
    simpa using le_of_tendsto_of_tendsto (r.const_sub (2*rate (Fintype.card C) (n+1) p))
      lim (Eventually.of_forall (fun i => (lose (φ i)).le)))
  have close : ∀ᶠ i in atTop, ∀ x, |(l (φ i)).w x - pairedLaw p x| ≤ ε := by
    refine eventually_all.mpr fun x => ?_
    have a := z x
    rw [eq] at a
    filter_upwards [Metric.tendsto_nhds.mp a ε he] with i hi
    exact (Real.dist_eq _ _ ▸ hi : |(l (φ i)).w x - pairedLaw p x| < ε).le
  obtain ⟨i,hi⟩ := close.exists
  obtain ⟨x,hx⟩ := far (φ i)
  exact hx.not_ge (hi x)

end Response.Regular.Low
