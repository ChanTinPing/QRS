module

public import Response.SAT.GCut
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Green
open Reflection Observation Disk.Geo
variable {A N : ChannelLaw} {ρ : ER.Law}

def cross (z : Scene State) : State × State :=
  ((z.1.1,z.2.2),(z.1.2,z.2.1))

theorem cross_map (A N : ChannelLaw) :
    MeasurePreserving cross (draw (coupled A A) N N)
      ((coupled A N).prod (coupled A N)) := by
  let a := A.toMeasure
  let b := N.toMeasure
  have h₁ := measurePreserving_prodAssoc a a (b.prod b)
  have h₂ := (MeasurePreserving.id a).prod
    ((MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := b) (ν := b)))
  have h₃ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc a b b).symm
  have h₄ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := a) (ν := b)).prod (MeasurePreserving.id b))
  have h₅ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b a b)
  have h₆ := (measurePreserving_prodAssoc a b (a.prod b)).symm
  exact h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

def half (s n : ℕ) (x : State) :=
  x.1.2.val * chi x.1 x.2 ^ n * loss s x.2.2.val

theorem term_eq (A N : ChannelLaw) (s n : ℕ) :
    (∫ z, term s n z ∂draw (coupled A A) N N) =
      coeff s * (∫ p, half s n p ∂coupled A N)^2 := by
  have he (z : Scene State) : term s n z =
      coeff s * (half s n (cross z).1 * half s n (cross z).2) := by
    simp only [term,top,base,mul_pow,half,cross]
    ring
  simp only [he,integral_const_mul,sq]
  conv_rhs =>
    rw [← integral_prod_mul,← (cross_map A N).map_eq,
      integral_map (cross_map A N).measurable.aemeasurable
        (show Measurable (fun z : State × State => half s n z.1 * half s n z.2)
          by unfold half chi loss; fun_prop).aestronglyMeasurable]

def vector (N : ChannelLaw) (s i : ℕ) :=
  ∫ p, loss s p.2.val * (1-p.1.val)^i ∂N.toMeasure

theorem half_eq (ha : Calibrated ρ A) (N : ChannelLaw) (s n : ℕ) :
    (∫ p, half s n p ∂coupled A N) = act ρ (vector N s) n := by
  have hf : Integrable (half s n) (coupled A N) := by
    apply compact_int
    unfold half chi loss
    fun_prop
  unfold coupled at *
  rw [integral_prod_symm _ hf]
  have he (y : Input) : (∫ x, half s n (x,y) ∂A.toMeasure) =
      U ρ n y.1.val * loss s y.2.val := by
    unfold half chi U trial
    dsimp only
    rw [integral_mul_const]
    congr 1
    simpa only [mul_comm y.1.val] using (ha (fun a => (1-y.1.val*a.val)^n) (by fun_prop)).2
  simp only [he,← L_bin,sum_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    simp only [mul_assoc,integral_const_mul,vector,mul_comm (loss s _)]
  intro i _
  apply compact_int
  unfold loss
  fun_prop

theorem cut_eq (ha : Calibrated ρ A) (N : ChannelLaw) (j : ℕ) :
    (∫ z, cut j z ∂draw (coupled A A) N N) =
      ∑ s ∈ Finset.range j, coeff s * ∑ n ∈ Finset.range j, act ρ (vector N s) n ^ 2 := by
  have hi (s n : ℕ) : Integrable (term s n) (draw (coupled A A) N N) := by
    unfold draw
    exact compact_int (term_cont _ _)
  unfold cut
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun n _ => hi s n)]
  apply sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun n _ => hi s n),mul_sum]
  exact sum_congr rfl fun n _ => by rw [term_eq,half_eq ha]
end Response.SAT.Green
#print axioms Response.SAT.Green.cut_eq
