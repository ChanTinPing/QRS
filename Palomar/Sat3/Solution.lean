module

public import Palomar.Sat3.Statement
public import SATReleaseModelAudit

@[expose] public section

noncomputable section
open Real Filter
open scoped Topology

namespace Palomar.Sat3
open Model.Response.SATModel Model.Response.SATModel.Upper Model.Response.SATModel.Field

private theorem armPrior_eq (d : ℝ) (P : Response.ER.Law) :
    Model.Response.SAT.armPrior d P = Response.SAT.armPrior d P := by
  have branch_eq (j : ℕ) :
      Model.Response.SAT.priorBranch P j = Response.SAT.priorBranch P j := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Model.Response.SAT.priorBranch, Response.SAT.priorBranch, ih]
        rfl
  have branches : Model.Response.SAT.priorBranch P = Response.SAT.priorBranch P :=
    funext branch_eq
  unfold Model.Response.SAT.armPrior Response.SAT.armPrior
  rw [branches]
  rfl

private theorem scalar_eq (d : ℝ) (P : Response.ER.Law) :
    Model.Response.SAT.scalar d P = Response.SAT.scalar d P := by
  apply Subtype.ext
  change (Model.Response.SAT.independent (Model.Response.SAT.armPrior d P)
    (Model.Response.SAT.armPrior d P)).map (Function.uncurry Model.Response.SAT.report) = _
  rw [armPrior_eq]
  rfl

private theorem trial_eq (b : ℝ) (P : Response.ER.Law) :
    trial b P = Response.SATModel.Upper.trial b P := by
  simp only [trial, Response.SATModel.Upper.trial, vertexPrice,
    Response.SATModel.Upper.vertexPrice, miss, Response.SATModel.Upper.miss, armPrior_eq]
  rfl

private theorem zeroAt_iff {b : ℝ} {P : Response.ER.Law} :
    ZeroAt b P ↔ Response.SATModel.ZeroAt b P := by
  constructor <;> intro h
  · exact ⟨h.nonneg, h.regular, h.nonzero, (scalar_eq _ _).symm.trans h.stationary,
      (trial_eq _ _).symm.trans h.score⟩
  · exact ⟨h.nonneg, h.regular, h.nonzero, (scalar_eq _ _).trans h.stationary,
      (trial_eq _ _).trans h.score⟩

private theorem orbitLimits_iff (P : Response.ER.Law) :
    Model.Response.SATSign.InOrbitLimits P ↔ Response.SATSign.InOrbitLimits P := by
  unfold Model.Response.SATSign.InOrbitLimits Response.SATSign.InOrbitLimits
  unfold Model.Response.SATSign.orbitLimits Response.SATSign.orbitLimits
  constructor
  · intro h s hs
    obtain ⟨⟨j, l, u⟩, hr, rfl⟩ := List.mem_map.mp hs
    exact h _ (List.mem_map.mpr ⟨(j, l, u), hr, rfl⟩)
  · intro h s hs
    obtain ⟨⟨j, l, u⟩, hr, rfl⟩ := List.mem_map.mp hs
    exact h _ (List.mem_map.mpr ⟨(j, l, u), hr, rfl⟩)

private theorem box_iff {P : Response.ER.Law} :
    P ∈ Box ↔ P ∈ Response.SATModel.Field.Box := by
  change (Model.Response.SATSign.InOrbitLimits P ∧ Model.Response.SAT.Regular P ∧
    invMoment P ≤ 5) ↔ (Response.SATSign.InOrbitLimits P ∧ Response.SAT.Regular P ∧
    Response.SATModel.invMoment P ≤ 5)
  rw [orbitLimits_iff]
  rfl

private theorem admissibleCount_eq (u : Bool) (n m : ℕ) :
    admissibleCount u n m = Response.SATModel.admissibleCount u n m := rfl

private theorem solvedCount_eq (u : Bool) (n m : ℕ) :
    solvedCount u n m = Response.SATModel.solvedCount u n m := rfl

private theorem fixedSat_eq (n m : ℕ) :
    fixedSat n m = Response.SATModel.fixedSat n m := rfl

private theorem scarce_eq (n m : ℕ) (r : ℝ) :
    scarce n m r = Response.SATModel.Upper.scarce n m r := rfl

private theorem properScarce_eq (u : Bool) (n m : ℕ) (r : ℝ) :
    properScarce u n m r = Response.SATModel.Upper.properScarce u n m r := rfl

private theorem density_eq_boundary : density = Response.SATModel.Boundary.density := by
  have onlyRoot : roots = {Response.SATModel.Boundary.density} := by
    ext b
    constructor
    · rintro ⟨hb, P, hP, hz⟩
      exact Set.mem_singleton_iff.mpr
        (Response.SATModel.Boundary.unique hb (box_iff.mp hP) (zeroAt_iff.mp hz)).1
    · intro h
      rcases Set.mem_singleton_iff.mp h with rfl
      exact ⟨Response.SATModel.Boundary.density_range, Response.SATModel.Boundary.prior,
        box_iff.mpr Response.SATModel.Boundary.in_box, zeroAt_iff.mpr Response.SATModel.Boundary.chosen⟩
  simp [density, onlyRoot]

/-- The score zero exists, belongs to the open numerical bracket and
has a unique witnessing law within the stated class. -/
theorem root_spec :
    4.2667842939638 < density ∧ density < 4.2667842940245 ∧
    ∃ P ∈ Box, ZeroAt density P ∧
      ∀ {b : ℝ} {Q : Model.Response.ER.Law}, b ∈ Set.Ioo lower upper →
        Q ∈ Box → ZeroAt b Q → b = density ∧ Q = P := by
  rw [density_eq_boundary]
  exact ⟨Response.SATModel.Boundary.threshold_enclosure.1, Response.SATModel.Boundary.threshold_enclosure.2,
    Response.SATModel.Boundary.prior, box_iff.mpr Response.SATModel.Boundary.in_box,
    zeroAt_iff.mpr Response.SATModel.Boundary.chosen,
    fun hb hQ hz => Response.SATModel.Boundary.unique hb (box_iff.mp hQ) (zeroAt_iff.mp hz)⟩

/-- For any clause count with limiting density a, the original
proper-clause models have an eventually nonempty finite sample space.
Below the root, satisfiability tends to one in both original models and
in the auxiliary independent literal model. Above the root the chance
that even the best assignment violates at most a positive linear number
of clauses decays exponentially in each model. -/
theorem random_3sat_threshold {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    (∀ u, ∀ᶠ n in atTop, 0 < admissibleCount u n (m n)) ∧
    (a < density →
      Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
        admissibleCount u n (m n)) atTop (𝓝 1)) ∧
    (density < a →
      (Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
        admissibleCount u n (m n)) atTop (𝓝 0)) ∧
      ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
        scarce n (m n) r ≤ exp (-k*n) ∧
        ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1))) := by
  simp only [admissibleCount_eq, solvedCount_eq, fixedSat_eq, scarce_eq, properScarce_eq,
    density_eq_boundary]
  have sides := Response.SATModel.Boundary.strict_threshold_actual ha hm
  refine ⟨fun u => (Response.SATModel.Boundary.count_threshold_actual ha hm u).1, ?_, ?_⟩
  · intro below
    exact ⟨(sides.1 below).1, fun u => (Response.SATModel.Boundary.count_threshold_actual ha hm u).2.1 below⟩
  · intro above
    exact ⟨⟨(sides.2 above).1, fun u => (Response.SATModel.Boundary.count_threshold_actual ha hm u).2.2 above⟩,
      Response.SATModel.Boundary.upper_tail above hm⟩

end Palomar.Sat3
