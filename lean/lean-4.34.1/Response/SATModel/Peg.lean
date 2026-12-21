module

public import Response.SATModel.Endpoint
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/- The logarithmic lattice is used only for finite point queries.
No assertion about the support of an infinite series is needed. -/
open scoped Classical

def peg (j : ℕ) (x : UnitInterval) : ℝ := if x = position j then 1 else 0
def point (P : Law) (j : ℕ) := ∫ s,peg j s ∂P.toMeasure
def fetch (f : ℕ → ℝ) (i j : ℕ) := if i ≤ j then f (j-i) else 0

theorem position_strict : StrictAnti (fun i => (position i).val) :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num)

theorem position_inj : Function.Injective position := fun _ _ h =>
  position_strict.injective (congrArg Subtype.val h)

theorem peg_int {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → UnitInterval} (hf : Measurable f) (j : ℕ) :
    Integrable (fun x => peg j (f x)) μ := by
  have hs : MeasurableSet {x | f x = position j} := hf (measurableSet_singleton _)
  refine ((integrable_const (μ:=μ) (1:ℝ)).indicator hs).congr ?_
  filter_upwards with x
  by_cases h : f x = position j <;> simp [Set.indicator,peg,h]

theorem peg_eval {P : Law} (i j : ℕ) :
    (∫ s,peg j (SAT.mult s (position i)) ∂P.toMeasure) = fetch (point P) i j := by
  unfold fetch
  split
  next h =>
    have he (s : UnitInterval) : SAT.mult s (position i) = position j ↔
        s = position (j-i) := by
      rw [Subtype.ext_iff,Subtype.ext_iff]
      change s.val * (31/32:ℝ)^i = (31/32:ℝ)^j ↔ s.val = (31/32:ℝ)^(j-i)
      nth_rw 1 [← Nat.sub_add_cancel h]
      rw [pow_add,mul_left_inj' (by positivity)]
    simp only [point,peg,he]
  next h =>
    have he (s : UnitInterval) : SAT.mult s (position i) ≠ position j := by
      intro hs
      have h' : (position j).val ≤ (position i).val := by
        rw [←hs]
        exact mul_le_of_le_one_left (position i).property.1 s.property.2
      exact (position_strict (lt_of_not_ge h)).not_ge h'
    simp [peg,he]

theorem peg_product (P : Law) {w : Table} (hw : 0 < purse w) (j : ℕ) :
    point (SAT.pushScalar SAT.mult_cont P (law w hw)) j =
      (pack w).total (fun s => fetch (point P) s.1 j) / purse w := by
  change (∫ u, peg j u ∂(independent P (law w hw)).map (Function.uncurry SAT.mult)) = _
  rw [integral_map SAT.mult_cont.measurable.aemeasurable
    (show Integrable (peg j) ((independent P (law w hw)).map (Function.uncurry SAT.mult)) from
      peg_int measurable_id j).aestronglyMeasurable]
  change (∫ z : Input,peg j (SAT.mult z.1 z.2) ∂P.toMeasure.prod (law w hw).toMeasure) = _
  rw [integral_prod_symm (fun z : Input => peg j (SAT.mult z.1 z.2))
      (peg_int SAT.mult_cont.measurable j),law_eval]
  simp_rw [peg_eval]

theorem peg_mixed (P : Law) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    HasSum (fun n => ER.poissonMass d n * point (word P n) j)
      (point (arm d P) j) := by
  have h := SAT.poisson_sum d (word P)
    (f := peg j) (peg_int measurable_id j)
  rw [max_eq_left hd] at h
  exact h

#print axioms peg_mixed
#print axioms peg_product
end Response.SATModel.Field.Mesh
