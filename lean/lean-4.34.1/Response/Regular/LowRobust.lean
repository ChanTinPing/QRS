module

public import Response.Regular.LowExact
@[expose] public section

open Real Finset Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular.Low
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p η : ℝ} (g : FixedInput C n p)

def approximate (p t : ℝ) (l : Probe.Law (TwoWords C n))
    (f : TwoWords C n → GoodWord C (n+1)) :=
  ∀ x, starLaw p x.val ≤ exp t * fiber f l.w x ∧ fiber f l.w x ≤ exp t * starLaw p x.val

theorem marginal_limit {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {l : ℕ → Probe.Law (TwoWords C n)} {μ : Probe.Law (TwoWords C n)}
    (z : ∀ a, Tendsto (fun j => (l j).w a) atTop (𝓝 (μ.w a)))
    (f : TwoWords C n → GoodWord C (n+1)) (h : ∀ j, approximate p (t j) (l j) f)
    (w : GoodWord C (n+1) → ℝ) :
    (∑ x, μ.w x * w (f x)) = ∑ i, starLaw p i.val * w i := by
  rw [integrate_fiber]
  refine sum_congr rfl fun x _ => congrArg (· * w x) ?_
  have e := fiber_limit z f x
  have t0 : Tendsto (fun j => exp (t j)) atTop (𝓝 (exp 0)) := (Real.continuous_exp.tendsto _).comp ht
  have a := le_of_tendsto_of_tendsto e (t0.mul_const (starLaw p x.val))
    (Eventually.of_forall fun j => (h j x).2)
  have b := ge_of_tendsto (t0.mul e) (Eventually.of_forall fun j => (h j x).1)
  simp only [exp_zero,one_mul] at a b
  exact le_antisymm a b

include g in
theorem robust (lo : LowOverlap C n p η) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ l : Probe.Law (TwoWords C n),
      approximate p t l Prod.fst → approximate p t l Prod.snd →
      (∀ a b, (inducedLaw wordPorts l).w (a,b) = (inducedLaw wordPorts l).w (b,a)) →
      (∀ i j : C, fiber centres l.w (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
      exponent l ≤ 2*rate (Fintype.card C) (n+1) p + ε := by
  by_contra! h
  have bad (i : ℕ) := h (1/((i:ℝ)+1)) (by positivity)
  choose t pos small l a b sym cap lose using bad
  obtain ⟨μ,φ,m,z⟩ := law_subsequence l
  have ht : Tendsto t atTop (𝓝 0) := squeeze_zero (fun i => (pos i).le)
    small tendsto_one_div_add_atTop_nhds_zero_nat
  have c : Coupling p μ.w := fun w =>
    ⟨marginal_limit (l:=l ∘ φ) (ht.comp m.tendsto_atTop) z Prod.fst (fun i => a (φ i)) w,
     marginal_limit (l:=l ∘ φ) (ht.comp m.tendsto_atTop) z Prod.snd (fun i => b (φ i)) w⟩
  have y := induced_limit (l:=l ∘ φ) z wordPorts
  have e := exact_bound g lo μ c (fun i j =>
    tendsto_nhds_unique_of_eventuallyEq (y (i,j)) (y (j,i))
      (Eventually.of_forall fun s => sym (φ s) i j))
    (fun i j => le_of_tendsto (fiber_limit (l:=l ∘ φ) z centres (some i,some j))
      (Eventually.of_forall fun s => cap (φ s) i j))
  have lim : Tendsto (fun i => exponent (l (φ i))) atTop (𝓝 (exponent μ)) :=
    (entropy_limit (l:=l ∘ φ) z).sub ((entropy_limit
      (l:=fun i => inducedLaw wordPorts (l (φ i))) y).const_mul _)
  have f := ge_of_tendsto lim (Eventually.of_forall (fun i => (lose (φ i)).le))
  linarith only [e,f,he]

end Response.Regular.Low
