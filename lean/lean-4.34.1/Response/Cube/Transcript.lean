module

public import Response.Cube.Order
public import Response.Cube.Assembly
public import Response.Cube.QueryTree
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {τ : ℝ}

def transcript (K : Finset (Edge d)) (ρ : Ranking K)
    (C : Finset (Finset (Edge d))) : Region d :=
  fun ω => (K ⊆ ω.2 ∧ negative C ω.2) ∧ ranking ω.1 K = ρ

def query (W : Finset (Edge d)) : Region d := fun ω => W ⊆ ω.2

def clockBits (d : ℕ) (τ : ℝ) : Law (Edge d) :=
  fun F => average d τ (fun ω => if F ω.2 then 1 else 0)

theorem cell_mass (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d))) :
    (Fintype.card (Equiv.Perm K) : ℝ) * mass (clockSampling d τ ht hu) (transcript K ρ C) =
      clockBits d τ (demand K (negative C)) := by
  unfold clockBits
  rw [← order_factor τ K ρ (negative C)]
  congr 1
  change average d τ _ = _
  congr 1
  funext ω
  exact @ite_congr _ _ _ _ _ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl)

theorem cell_test (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d)))
    (W : Finset (Edge d)) :
    (Fintype.card (Equiv.Perm K) : ℝ) *
      loss (clockSampling d τ ht hu) (query W) (transcript K ρ C) =
      clockBits d τ (demand K (demand W (negative C))) := by
  unfold clockBits
  rw [← order_factor τ K ρ (demand W (negative C))]
  congr 1
  change average d τ _ = _
  congr 1
  funext ω
  simp only [transcript,query,cell]
  exact @ite_congr _ _ _ _ _ _ _ _ _ (propext (by unfold demand; tauto)) (fun _ => rfl) (fun _ => rfl)

theorem cell_ratio (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d)))
    (W : Finset (Edge d)) (h : 0 < mass (clockSampling d τ ht hu) (transcript K ρ C)) :
    loss (clockSampling d τ ht hu) (query W) (transcript K ρ C) =
      mass (clockSampling d τ ht hu) (transcript K ρ C) *
        (clockBits d τ (demand K (demand W (negative C))) /
          clockBits d τ (demand K (negative C))) := by
  rw [← cell_mass ht hu K ρ C,← cell_test ht hu K ρ C W]
  have p : (0:ℝ) < Fintype.card (Equiv.Perm K) := by positivity
  field_simp

theorem transcript_kernel (ht : 0 < τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d)))
    (h : 0 < mass (clockSampling d τ ht.le hu) (transcript K ρ C)) :
    ∃ R, Bits τ (univ \ K) R ∧ 0 < R (negative (shorten K C)) ∧
      ∀ W, loss (clockSampling d τ ht.le hu) (query W) (transcript K ρ C) =
        mass (clockSampling d τ ht.le hu) (transcript K ρ C) *
          actual R (shorten K C) (W \ K) := by
  have hp : 0 < clockBits d τ (demand K (negative C)) := by
    rw [← cell_mass ht.le hu K ρ C]
    positivity
  have law : Bits τ univ (clockBits d τ) := active_bits d τ ht.le hu
  obtain ⟨R,hR,pos,e⟩ := posterior law K (subset_univ _) C hp ht
  refine ⟨R,hR,pos,?_⟩
  intro W
  rw [cell_ratio _ _ _ _ _ _ h,e]
  rfl

/-- The concrete root test has the exact mass required by a Search
node. The only post-activation input here is the query comparison. -/
theorem concrete_root (ht : 0 < τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d)))
    (h : 0 < mass (clockSampling d τ ht.le hu) (transcript K ρ C))
    {o : Vertex d} {I : Finset (Fin d)} {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {R : Finset (Row d)} (hk : clean o I i j K) (hist : RootHistory o I i j K R (shorten K C))
    (small : ((R.filter fun t => hits o I i j (side t.1 t.2)).card * (2:ℕ) : ℕ) * τ ≤ 1/4)
    {x b r z : ℝ} (cmp : Comparison x (b^2) r z) (err : r+z ≤ b^2/4) :
    ∃ a, RootTrial d τ b a (a*x) ∧
      loss (clockSampling d τ ht.le hu) (activated o i j) (transcript K ρ C) =
        mass (clockSampling d τ ht.le hu) (transcript K ρ C) * a := by
  have hp : 0 < clockBits d τ (demand K (negative C)) := by
    rw [← cell_mass ht.le hu K ρ C]
    positivity
  have law : Bits τ univ (clockBits d τ) := active_bits d τ ht.le hu
  exact ⟨_,trial_from_transcript hi hj ne hk hist ht hu law (subset_univ _) (subset_univ _)
    (fun _ _ => subset_univ _) hp small cmp err,cell_ratio ht.le hu K ρ C _ h⟩

end Response.Cube
