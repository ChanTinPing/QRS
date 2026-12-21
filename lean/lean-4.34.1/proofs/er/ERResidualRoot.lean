module

public import ERResidualBoth
@[expose] public section

/-! Count the true graph holes inside each visible observation. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H T : ℕ} [NeZero H] [NeZero T]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)



omit [NeZero T] [Nonempty A] in
theorem graph_nomination (o : obs b T) (f : S → ℝ) :
    avg (uniform S) (fun r => if (∀ y, ¬(encode b o).2.1 r y) then f r else 0) =
      (H:ℝ) / Fintype.card S * avg (graphDraw H (encode b o)) f := by
  let E := b.holeNumbering o.1
  have sum : (∑ x : {s : S // ∀ y, ¬ o.1.val.2 s y}, f x.val) =
      ∑ i : Fin H, f (graphHole H (encode b o).2.1 i) := by
    symm
    exact Fintype.sum_equiv E _ _ fun i => congrArg f (hole_number b o i)
  have hH : (H:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  rw [graphDraw,avg_push]
  change (∑ s : S, (Fintype.card S:ℝ)⁻¹ * (if (∀ y, ¬o.1.val.2 s y) then f s else 0)) =
    (H:ℝ)/Fintype.card S * ∑ i : Fin H, (Fintype.card (Fin H):ℝ)⁻¹ * f (graphHole H (encode b o).2.1 i)
  rw [← mul_sum,← mul_sum,← sum_filter,← Finset.sum_subtype_eq_sum_filter,← sum,Fintype.card_fin]
  field_simp
  simp

variable (T : ℕ) [NeZero T] (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

theorem named_split :
    (H:ℝ) / Fintype.card S * oldRead b u star layout T a g =
      avg (uniform S) (fun r => physicalRead b T b.original (fun o q =>
        if (∀ y, ¬ o.2.1 r y) then namedRead b T a g r o q else 0)) := by
  rw [physical_old]
  simp_rw [read_as_physical b u star layout]
  rw [← Probe.scale,Probe.swap (uniform S)]
  apply congrArg (avg (obsLaw b u star layout T))
  funext o
  exact (graph_nomination b o (fun r => namedRead b T a g r (encode b o)
    (tapePosterior b u star layout o))).symm

#print axioms named_split
end Response.ERLower.Macro
