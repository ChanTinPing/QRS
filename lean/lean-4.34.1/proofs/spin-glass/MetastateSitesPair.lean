module

public import MetastateSitesTilt
@[expose] public section

namespace FVGibbs.Metastate.Sites
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap Real SpinReweight
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
    {u : ℕ → ℕ} {ρ : JointLaw}

/-!
# Exact propagation of zero word moments under the joint law

For each fixed pattern of resampled bonds the tilted state has the same
marginal law as the original state, by the exchange identity. This passes
exact zeroes through three remote resamplings with high probability.
-/

def lost (β σ : ℝ) (w : List ℤ) (F : Finset Key) : Set Trial :=
  {z | code z.1.2 w = 0 ∧ code (T β σ F z.1.1 z.2 z.1.2) w ≠ 0}

theorem lost_small (hj : Middle j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) (w : List ℤ)
    {F : ℕ → Finset Key}
    (hl : ∀ᵐ z ∂draws ρ ν, Tendsto (fun n => T β σ (F n) z.1.1 z.2 z.1.2) atTop (𝓝 z.1.2)) :
    Tendsto (fun n => (draws ρ ν).real (lost β σ w (F n))) atTop (𝓝 0) := by
  let f := fun z : (Ω × Ω) × State => code z.2 w
  have mf : Measurable f :=
    ((continuous_apply w).comp (continuous_code.comp continuous_snd)).measurable
  have hf : MeasurableSet {z | f z = 0} := measurableSet_eq_fun mf measurable_const
  let x := fun z : Trial => code z.1.2 w
  let y := fun n => f ∘ weighted (T β σ) (F n)
  have mx : Measurable x :=
    ((continuous_apply w).comp (continuous_code.comp continuous_fst.snd)).measurable
  have ha := act β σ hj
  refine no_escape mx (y := y)
    (fun n => mf.comp (ha.continuous_weighted (F n)).measurable) ?_ ?_
  · intro n
    have he := congrArg (fun m : Measure ((Ω × Ω) × State) => m {z | f z = 0})
      (exchange_limit hu ht ha (F n))
    simp only [Measure.map_apply (ha.continuous_weighted (F n)).measurable hf,
      Measure.map_apply (continuous_moved (F n)).measurable hf] at he
    exact he
  · exact hl.mono fun _ hz => tendsto_code hz w

theorem pair_transfer (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β) (hj : Middle j)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ))
    (a b : ℤ) (w : List ℤ) :
    ∀ᵐ z ∂(ρ : Measure (Ω × State)), code z.2 w = 0 → code z.2 (a :: b :: w) = 0 := by
  by_cases hab : a = b
  · subst b
    refine ae_of_all _ fun z h => ?_
    have he (x : Config) : FVGibbs.word x (a :: a :: w) = FVGibbs.word x w := by
      change spin x a * (spin x a * FVGibbs.word x w) = FVGibbs.word x w
      unfold spin
      split <;> ring
    simpa only [code,he] using h
  let E : Set (Ω × State) := {z | code z.2 w = 0 ∧ code z.2 (a :: b :: w) ≠ 0}
  have meas (v : List ℤ) : Measurable (fun z : Ω × State => code z.2 v) :=
    ((continuous_apply v).comp (continuous_code.comp continuous_snd)).measurable
  have he : MeasurableSet E := (measurableSet_eq_fun (meas w) measurable_const).inter
    (measurableSet_eq_fun (meas _) measurable_const).compl
  rw [ae_iff]
  simp only [not_imp]
  change (ρ : Measure (Ω × State)) E = 0
  by_contra hp
  obtain ⟨c,hc,hc'⟩ := fresh hi hm hv he hp
  let d := max a b + 1
  let r := fun k : ℕ => d + k
  let e := fun k : ℕ => (a,r k)
  let f := fun k : ℕ => (b,r k)
  have hd : a < d := by unfold d; omega
  have hd' : b < d := by unfold d; omega
  have hne (k : ℕ) : e k ≠ f k := by simp [e,f,hab]
  have ha := move_zero hs hv (first_marginal ht) β a d hd
  have hb' := move_zero hs hv (first_marginal ht) β b d hd'
  have h₁ := lost_small hj hu ht w (F := fun k => {e k})
    (ha.mono fun _ hz => tilt_limit hz tendsto_const_nhds)
  have h₂ := lost_small hj hu ht w (F := fun k => {f k})
    (hb'.mono fun _ hz => tilt_limit hz tendsto_const_nhds)
  have h₃ := lost_small hj hu ht w (F := fun k => {e k,f k}) (by
    filter_upwards [ha,hb'] with z hz hz'
    have hh := tilt_limit hz (tilt_limit hz' (tendsto_const_nhds (x := z.1.2)))
    exact hh.congr fun k => (T_insert β σ {f k} z.1.1 z.2 (e := e k)
      (by simp [hne k]) z.1.2).symm)
  have hl := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at hl
  apply hc.not_ge
  refine ge_of_tendsto hl (Eventually.of_forall fun k => ?_)
  have hsub : changed E (e k) (f k) ⊆
      (lost β σ w {e k} ∪ lost β σ w {f k}) ∪ lost β σ w {e k,f k} := by
    rintro z ⟨⟨hz,hn⟩,hx,hy⟩
    by_contra h
    have hx' : code (T β σ {e k} z.1.1 z.2 z.1.2) w = 0 :=
      not_not.mp fun h' => h (Or.inl (Or.inl ⟨hz,h'⟩))
    have hy' : code (T β σ {f k} z.1.1 z.2 z.1.2) w = 0 :=
      not_not.mp fun h' => h (Or.inl (Or.inr ⟨hz,h'⟩))
    have hz' : code (T β σ {e k,f k} z.1.1 z.2 z.1.2) w = 0 :=
      not_not.mp fun h' => h (Or.inr ⟨hz,h'⟩)
    exact hn (pair_zero (r := r k) hb hab (by unfold r; omega) (by unfold r; omega)
      hx hy hz hx' hy' hz')
  exact (hc' _ _ (hne k)).trans ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)))

end
end FVGibbs.Metastate.Sites
