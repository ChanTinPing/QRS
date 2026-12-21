module

public import Response.Cube.ClockOrder
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Clock
variable {d : ℕ} {K : Finset (Edge d)}

def activeAll (K : Finset (Edge d)) (t : ℝ) :=
  (Set.univ.pi fun _ : K => Iic t : Set (K → ℝ))

theorem active_iff {t : ℝ} {x : K → ℝ} : x ∈ activeAll K t ↔ ∀ i, x i ≤ t := by
  exact ⟨fun h i => h i (mem_univ _),fun h i _ => h i⟩

theorem active_meas (K : Finset (Edge d)) (t : ℝ) : MeasurableSet (activeAll K t) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iic)

theorem active_mass (K : Finset (Edge d)) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1) :
    (clocks K).μ.real (activeAll K t) = t^K.card := by
  have h := uniform_below ht hi
  unfold Measure.real at h
  simp only [clocks,activeAll,Measure.real,Measure.pi_pi]
  simp [h]

def bin (t : ℝ) (σ : Ranking K) := activeAll K t ∩ orderedBy σ

theorem bin_meas (t : ℝ) (σ : Ranking K) : MeasurableSet (bin t σ) :=
  (active_meas _ _).inter (ordered_meas σ)

theorem same_mass (t : ℝ) (σ ρ : Ranking K) :
    (clocks K).μ.real (bin t σ) = (clocks K).μ.real (bin t ρ) := by
  let f := ρ.symm.trans σ
  have e : (fun x => x ∘ f) ⁻¹' bin t ρ = bin t σ := by
    ext x
    have eq : (x ∘ f) ∘ ρ = x ∘ σ := by funext i; simp [f]
    simp only [mem_preimage,bin,mem_inter_iff,active_iff,orderedBy,mem_ofPred_eq,eq]
    exact and_congr ((show (∀ i, x i ≤ t) ↔ ∀ i, x (f i) ≤ t from f.surjective.forall).symm) Iff.rfl
  rw [← e,(reindex f).measureReal_preimage (bin_meas t ρ).nullMeasurableSet]

theorem disjoint (t : ℝ) {σ ρ : Ranking K} (h : σ ≠ ρ) :
    Disjoint (bin t σ) (bin t ρ) :=
  Set.disjoint_left.mpr fun _ a b => h (unique a.2 b.2)

theorem total (t : ℝ) (K : Finset (Edge d)) :
    activeAll K t =ᵐ[(clocks K).μ] ⋃ σ : Ranking K, bin t σ := by
  filter_upwards [untied K] with x hx
  obtain ⟨σ,a⟩ := sorted hx
  exact ⟨fun b => mem_iUnion.mpr ⟨σ,b,a⟩, fun e =>
    let ⟨_,h⟩ := mem_iUnion.mp e
    h.1⟩

theorem bin_mass (σ : Ranking K) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1) :
    (clocks K).μ.real (bin t σ) = t^K.card / Fintype.card (Ranking K) := by
  have h := active_mass K ht hi
  rw [measureReal_congr (total t K),measureReal_iUnion_fintype
    (fun _ _ ne => disjoint _ ne) (bin_meas _)] at h
  have p : 0 < (Fintype.card (Ranking K):ℝ) := by
    let : Nonempty (Ranking K) := ⟨σ⟩
    positivity
  rw [eq_div_iff p.ne',mul_comm,← h]
  simp_rw [fun ρ => same_mass t ρ σ]
  simp

end Response.Cube.Ideal.Clock
