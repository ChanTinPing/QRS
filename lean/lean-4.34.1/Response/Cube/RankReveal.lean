module

public import Response.Cube.Relative
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

theorem Cell.equipartition {X : Space} (D : Cell X) {ι : Type} (L : Finset ι)
    (ne : L.Nonempty) (f : ι → Set X.Ω) (hm : ∀ i, MeasurableSet (f i))
    (apart : (L : Set ι).PairwiseDisjoint f)
    (total : D.set =ᵐ[X.μ] ⋃ i ∈ L, f i)
    (same : ∀ i j, X.μ.real (f i) = X.μ.real (f j)) :
    ∃ g : ι → Cell X, D.Split L g ∧ ∀ i, (g i).set = f i := by
  have p : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  have size : ∀ i, X.μ.real (f i) = X.μ.real D.set/L.card := by
    intro i
    rw [measureReal_congr total,measureReal_biUnion_finset apart (fun j _ => hm j)]
    simp_rw [fun j => same j i]
    rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ p.ne']
  let g := fun i => (⟨f i,hm i,(size i).symm ▸ div_pos D.pos p⟩ : Cell X)
  exact ⟨g,⟨ne,apart,total,fun i _ => size i⟩,fun _ => rfl⟩

namespace Clock
variable {X Y : Space} {d : ℕ} {K J : Finset (Edge d)} {t : ℝ}

/-- A complete transcript that separates the ordered active clocks
from the rest of the ideal sample. All earlier failed constraints
may be retained on the second coordinate. -/
structure Layout (X Y : Space) (J : Finset (Edge d)) where
  times : X.Ω → J → ℝ
  other : X.Ω → Y.Ω
  law : Draw X (pair (clocks J) Y) (fun x => (times x,other x))
  event : Set Y.Ω
  meas : MeasurableSet event

namespace Layout
variable (a : Layout X Y J)

def condition (B : Set (J → ℝ)) :=
  (fun x => (a.times x,a.other x)) ⁻¹' (B ×ˢ a.event)

theorem separate {B : Set (J → ℝ)} (h : MeasurableSet B) :
    X.μ.real (a.condition B) = (clocks J).μ.real B * Y.μ.real a.event := by
  rw [condition,a.law.measureReal_preimage (h.prod a.meas).nullMeasurableSet,rect]

theorem split {D : Cell X} {L : Finset (Ranking J)} {B : Set (J → ℝ)}
    (ne : L.Nonempty) (state : D.set = a.condition B)
    (partition : B =ᵐ[(clocks J).μ] ⋃ σ ∈ L, bin t σ) :
    ∃ g : Ranking J → Cell X, D.Split L g ∧ ∀ σ, (g σ).set = a.condition (bin t σ) := by
  apply D.equipartition L ne (fun σ => a.condition (bin t σ))
  · exact fun σ => ((bin_meas t σ).prod a.meas).preimage a.law.measurable
  · intro σ _ ρ _ ne
    exact Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp (disjoint t ne) h.1 k.1
  · rw [state]
    have times : Draw X (clocks J) a.times := measurePreserving_fst.comp a.law
    filter_upwards [times.quasiMeasurePreserving.ae partition] with x hx
    change (a.times x ∈ B ∧ a.other x ∈ a.event) ↔ _
    rw [show a.times x ∈ B ↔ a.times x ∈ ⋃ σ ∈ L, bin t σ from by simpa only [eq_iff_iff] using hx]
    constructor
    · rintro ⟨m,h⟩
      obtain ⟨σ,hσ,u⟩ := mem_iUnion₂.mp m
      exact mem_iUnion₂.mpr ⟨σ,hσ,u,h⟩
    · intro h
      obtain ⟨σ,hσ,u,w⟩ := mem_iUnion₂.mp h
      exact ⟨mem_iUnion₂.mpr ⟨σ,hσ,u⟩,w⟩
  · intro i j
    rw [a.separate (bin_meas t i),a.separate (bin_meas t j),same_mass t i j]

theorem reveal {D : Cell X} (sub : K ⊆ J) (ρ : Ranking K)
    (state : D.set = a.condition (refinement sub ρ t)) :
    ∃ g : Ranking J → Cell X, D.Split (extensions ρ J) g ∧
      ∀ σ, (g σ).set = a.condition (bin t σ) :=
  a.split (extensions_nonempty ρ J) state (refine_ae sub ρ t)

end Layout
end Clock
end Response.Cube.Ideal
