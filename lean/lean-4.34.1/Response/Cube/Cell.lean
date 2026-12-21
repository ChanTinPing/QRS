module

public import Response.Cube.Forest
public import Response.Cube.Rules
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal
open scoped Classical

structure Cell (X : Space) where
  set : Set X.Ω
  meas : MeasurableSet set
  pos : 0 < X.μ.real set

namespace Cell
variable {X : Space} (D : Cell X)

def chance (A : Set X.Ω) := X.μ.real (D.set ∩ A) / X.μ.real D.set

theorem nonneg (A : Set X.Ω) : 0 ≤ D.chance A :=
  div_nonneg measureReal_nonneg D.pos.le

theorem upper (A : Set X.Ω) : D.chance A ≤ 1 :=
  (div_le_one D.pos).mpr (measureReal_mono inter_subset_left)

theorem full {A : Set X.Ω} (h : D.set ⊆ A) : D.chance A = 1 := by
  rw [chance,inter_eq_self_of_subset_left h,div_self D.pos.ne']

theorem none {A : Set X.Ω} (h : Disjoint D.set A) : D.chance A = 0 := by
  rw [chance,disjoint_iff_inter_eq_empty.mp h,measureReal_empty,zero_div]

structure Fork (L R : Cell X) (p : ℝ) : Prop where
  apart : Disjoint L.set R.set
  total : D.set =ᵐ[X.μ] L.set ∪ R.set
  yes : X.μ.real L.set = p * X.μ.real D.set

structure Split {ι : Type} (L : Finset ι) (f : ι → Cell X) : Prop where
  ne : L.Nonempty
  apart : (L : Set ι).PairwiseDisjoint fun i => (f i).set
  total : D.set =ᵐ[X.μ] ⋃ i ∈ L, (f i).set
  size : ∀ i ∈ L, X.μ.real (f i).set = X.μ.real D.set / L.card

variable {D}

theorem Fork.average {L R : Cell X} {p : ℝ} (h : D.Fork L R p)
    {A : Set X.Ω} (ha : MeasurableSet A) :
    D.chance A = blend p (L.chance A) (R.chance A) := by
  have r : X.μ.real R.set = (1-p)*X.μ.real D.set := by
    have e := measureReal_congr h.total
    rw [measureReal_union h.apart R.meas,h.yes] at e
    linarith
  have e : D.set ∩ A =ᵐ[X.μ] (L.set ∩ A) ∪ (R.set ∩ A) := by
    rw [← union_inter_distrib_right]
    filter_upwards [h.total] with x hx
    exact and_congr hx Iff.rfl
  have pd := D.pos
  have pl := L.pos
  have pr := R.pos
  have a := (eq_div_iff pd.ne').mpr h.yes.symm
  have b := (eq_div_iff pd.ne').mpr r.symm
  unfold chance blend
  rw [measureReal_congr e,measureReal_union
    (h.apart.mono inter_subset_left inter_subset_left) (R.meas.inter ha),b,a]
  field_simp

theorem Split.average {ι : Type} {L : Finset ι} {f : ι → Cell X}
    (h : D.Split L f) {A : Set X.Ω} (ha : MeasurableSet A) :
    D.chance A = (∑ i ∈ L, (f i).chance A)/L.card := by
  have e : D.set ∩ A =ᵐ[X.μ] ⋃ i ∈ L, ((f i).set ∩ A) := by
    simp only [← iUnion_inter]
    filter_upwards [h.total] with x hx
    exact and_congr hx Iff.rfl
  have dis : (L : Set ι).PairwiseDisjoint (fun i => (f i).set ∩ A) :=
    fun _ hi _ hj ne => (h.apart hi hj ne).mono inter_subset_left inter_subset_left
  have pd := D.pos
  have p : 0 < (L.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h.ne
  unfold chance
  rw [measureReal_congr e,measureReal_biUnion_finset dis (fun i _ => (f i).meas.inter ha),
    Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.size i hi]
  field_simp

end Cell
end Response.Cube.Ideal
