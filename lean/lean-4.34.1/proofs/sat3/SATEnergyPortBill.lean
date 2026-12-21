module

public import SATEnergyPortSelected
public import SATEnergyPortProduct
@[expose] public section

/-! The finite fixed point dominates the likelihood bill of every selected
head. Only this inequality will pass through the cofinal weak limit. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {A X J W : Type} [Fintype A] [Fintype X] [Fintype W] {n : ℕ} [Countable J]

theorem bill (i : Fin n) (v : ProbabilityMeasure (SimplexRow A))
    (p : Probe.Law A) (hp : ∀ a, 0 < p.w a)
    (hb : ∀ a, (∫ q,q.val a ∂(v : Measure (SimplexRow A))) = p.w a)
    (μ : Probe.Law X) (w : X → Fin n → A) (t : ℝ)
    (f : UnitTest A) (u : A → Option J) (g : CompactPosterior J →ᵇ ℝ)
    (tags : W → OtherSlots i → J) (out : W → J) (a : W → ℝ)
    (h : ∀ q : Fin n → SimplexRow A, finiteLikelihoodWeightedReport out g
      (weight tags a (fun k => cutRow u (q k.val))) ≤
        t * (3 * avg μ (likelihood w p i q) + fromWords μ w p i f q)) :
    charge tags out a g (fun _ => cutLaw u v) ≤
      t * (3 + ∫ q,fromWords μ w p i f q ∂Measure.pi (fun _ => (v : Measure _))) := by
  let base := Measure.pi (fun _ : Fin n => (v : Measure (SimplexRow A)))
  let lift := fun q : Fin n → SimplexRow A => fun k : OtherSlots i => cutRow u (q k.val)
  let read := fun y => finiteLikelihoodWeightedReport out g (weight tags a y)
  have hr : Continuous read := by
    apply (finiteLikelihoodWeightedReport_continuous out g).comp
    apply continuous_pi
    intro z
    exact continuous_const.mul (continuous_finsetProd _ (fun k _ =>
      (compactPosteriorCoeff (tags z k)).continuous.comp (continuous_apply k)))
  have hu : (ProbabilityMeasure.pi (fun _ : OtherSlots i => cutLaw u v) : Measure _) =
      base.map lift := (punctured_map u i v).map_eq.symm
  unfold charge
  rw [hu]
  refine (integral_map (punctured_map u i v).measurable.aemeasurable
    (f:=read) hr.aestronglyMeasurable).trans_le ?_
  have hl : Continuous lift :=
    continuous_pi fun k => (cutRow_continuous u).comp (continuous_apply k.val)
  have hn : Integrable (fun q => avg μ (likelihood w p i q)) base :=
    (norm_cont μ w p i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fromWords μ w p i f) base :=
    (read_cont μ w p i f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono ((hr.comp hl).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (((hn.const_mul 3).add he).const_mul t) h).trans_eq ?_
  change (∫ q,t * (3 * avg μ (likelihood w p i q) + fromWords μ w p i f q) ∂base) = _
  rw [integral_const_mul,integral_add (hn.const_mul 3) he]
  simp only [integral_const_mul,base,norm_one μ w p i v hb hp,mul_one]

omit [Countable J] in
theorem singleton_cut (u : A → Option J) (j : J) (b : A) (h : ∀ a, u a = some j ↔ a=b)
    (x : A → ℝ) : fibreWeight u x (some j) = x b := by
  let : DecidablePred (fun a => u a = some j) := fun _ => Classical.propDecidable _
  unfold fibreWeight
  rw [sum_eq_single b]
  · intro y hy hyb
    exact (hyb ((h y).mp (mem_filter.mp hy).2)).elim
  · intro hh
    exact (hh (mem_filter.mpr ⟨mem_univ b,(h b).mpr rfl⟩)).elim

#print axioms bill
end Response.SATModel.ReverseReport.PortHead
