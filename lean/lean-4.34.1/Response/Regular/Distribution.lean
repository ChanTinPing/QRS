module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
open SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Response.Regular

def admissible (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n | Even (d*n)}

def sample (d n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => G.IsRegularOfDegree d

def cdf (d k n : ℕ) : ℝ :=
  ((sample d n).filter fun G => G.Colorable k).card / ((sample d n).card : ℝ)

def mass (d k n : ℕ) : ℝ :=
  ((sample d n).filter fun G => G.chromaticNumber = ↑k).card / ((sample d n).card : ℝ)

/-- Exact distribution for uniform simple labelled regular graphs. We use
the convention 0/0 = 0 for infeasible sample sizes. -/
theorem mass_eq (d k n : ℕ) : mass d (k+1) n = cdf d (k+1) n - cdf d k n := by
  have part := Finset.card_filter_add_card_filter_not
    (s := (sample d n).filter fun G => G.Colorable (k+1)) (fun G => G.Colorable k)
  rw [Finset.filter_filter, Finset.filter_filter] at part
  have first : (fun G : SimpleGraph (Fin n) => G.Colorable (k+1) ∧ G.Colorable k) =
      (fun G => G.Colorable k) := by
    funext G
    exact propext ⟨And.right,fun h => ⟨h.mono (by omega),h⟩⟩
  have second : (fun G : SimpleGraph (Fin n) => G.Colorable (k+1) ∧ ¬G.Colorable k) =
      (fun G => G.chromaticNumber = ↑(k+1)) := by
    funext G
    apply propext
    constructor
    · rintro ⟨up,lo⟩
      refine le_antisymm up.chromaticNumber_le (le_chromaticNumber_iff_colorable.mpr ?_)
      intro j hj
      exact Nat.lt_of_not_ge fun le => lo (hj.mono le)
    · intro eq
      rw [← chromaticNumber_le_iff_colorable, ← chromaticNumber_le_iff_colorable, eq]
      exact ⟨le_rfl,not_le_of_gt (by exact_mod_cast Nat.lt_succ_self k)⟩
  have fa : ((sample d n).filter fun G => G.Colorable (k+1) ∧ G.Colorable k) =
      ((sample d n).filter fun G => G.Colorable k) :=
    Finset.filter_congr fun g _ => iff_of_eq (congrFun first g)
  have fb : ((sample d n).filter fun G => G.Colorable (k+1) ∧ ¬G.Colorable k) =
      ((sample d n).filter fun G => G.chromaticNumber = ↑(k+1)) :=
    Finset.filter_congr fun g _ => iff_of_eq (congrFun second g)
  rw [fa,fb] at part
  unfold mass cdf
  rw [← part]
  simp only [Nat.cast_add, add_div, add_sub_cancel_left]

/-- Equation (4) supplies the two adjacent limits used here. -/
theorem adjacent {d k : ℕ} (low : Tendsto (cdf d k) (admissible d) (nhds 0))
    (high : Tendsto (cdf d (k+1)) (admissible d) (nhds 1)) :
    Tendsto (mass d (k+1)) (admissible d) (nhds 1) := by
  rw [show mass d (k+1) = fun n => cdf d (k+1) n - cdf d k n from funext (mass_eq d k)]
  simpa using high.sub low

