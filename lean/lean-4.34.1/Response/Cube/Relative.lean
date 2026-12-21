module

public import Response.Cube.UniformClocks
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Clock
open scoped Classical
variable {d : ℕ} {K J : Finset (Edge d)} {σ : Ranking J} {ρ : Ranking K}

theorem rank_order (u : Edge d → ℝ) (π : Order d) (K : Finset (Edge d)) :
    (fun i : K => u i.val) ∈ orderedBy (ranking π K) ↔
      (subsequence π K).Pairwise (fun i j => u i < u j) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj ne
    let a : Fin K.card := ⟨i,by rwa [← sub_length π K]⟩
    let b : Fin K.card := ⟨j,by rwa [← sub_length π K]⟩
    exact h (show a < b from ne)
  · intro h a b ne
    exact h a.val b.val (by rw [sub_length]; exact a.isLt) (by rw [sub_length]; exact b.isLt) ne

theorem restriction (u : Edge d → ℝ) (π : Order d) (sub : K ⊆ J)
    (h : (fun i : J => u i.val) ∈ orderedBy (ranking π J)) :
    (fun i : K => u i.val) ∈ orderedBy (ranking π K) := by
  rw [rank_order,sub_restrict sub π]
  exact List.Pairwise.filter _ ((rank_order u π J).mp h)

def restrict (sub : K ⊆ J) (x : J → ℝ) := fun i : K => x ⟨i.val,sub i.property⟩

theorem extends_iff (sub : K ⊆ J) {x : J → ℝ} (ord : x ∈ orderedBy σ) :
    σ ∈ extensions ρ J ↔ restrict sub x ∈ orderedBy ρ := by
  obtain ⟨f,h,_⟩ := rank_unique 1 J σ
  let π := liftPerm J f * 1
  let u := fun e : Edge d => if he : e ∈ J then x ⟨e,he⟩ else 0
  have eq : (fun i : J => u i.val) = x := by
    funext i
    simp [u]
  have e : (fun i : K => u i.val) = restrict sub x := by
    funext i
    simp [u,sub i.property,restrict]
  have hj : ranking π J = σ := h
  have ho : (fun i : J => u i.val) ∈ orderedBy (ranking π J) := by rw [eq,hj]; exact ord
  have a := restriction u π sub ho
  rw [e] at a
  rw [← hj,extension_iff sub]
  exact ⟨fun g => g ▸ a,fun b => unique a b⟩

def refinement (sub : K ⊆ J) (ρ : Ranking K) (t : ℝ) :=
  activeAll J t ∩ (restrict sub ⁻¹' orderedBy ρ)

theorem refinement_meas (sub : K ⊆ J) (ρ : Ranking K) (t : ℝ) :
    MeasurableSet (refinement sub ρ t) :=
  (active_meas _ _).inter ((ordered_meas ρ).preimage (measurable_pi_iff.mpr fun i =>
    measurable_pi_apply (⟨i.val,sub i.property⟩ : J)))

theorem refine_ae (sub : K ⊆ J) (ρ : Ranking K) (t : ℝ) :
    refinement sub ρ t =ᵐ[(clocks J).μ] ⋃ σ ∈ extensions ρ J, bin t σ := by
  filter_upwards [untied J] with x hx
  constructor
  · intro h
    obtain ⟨σ,b⟩ := sorted hx
    exact mem_iUnion₂.mpr ⟨σ,(extends_iff sub b).mpr h.2,h.1,b⟩
  · intro h
    obtain ⟨σ,hσ,a,b⟩ := mem_iUnion₂.mp h
    exact ⟨a,(extends_iff sub b).mp hσ⟩

end Response.Cube.Ideal.Clock
