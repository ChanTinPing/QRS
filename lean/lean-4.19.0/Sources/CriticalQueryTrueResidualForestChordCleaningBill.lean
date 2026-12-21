module

public import CriticalQueryTrueResidualForestChordAliasSeparation
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def forestHomTestMass (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (Q : (ForestPosition t→X)→ℝ) : ℝ :=
  ∑ a∈forestLabelings H G t none,Q (forest_labeling_positions_equiv t a)/
    ((forestLabelings H G t none).card:ℝ)

theorem forest_hom_mass_mono (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (Q R : (ForestPosition t→X)→ℝ) (h : ∀ f,Q f≤R f) :
    forestHomTestMass H G t Q≤forestHomTestMass H G t R := by
  apply sum_le_sum
  intro a _
  exact div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _)

theorem forest_hom_mass_sum {I : Type*} (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (S : Finset I) (Q : I→(ForestPosition t→X)→ℝ) :
    forestHomTestMass H G t (fun g=>∑ i∈S,Q i g)=∑ i∈S,forestHomTestMass H G t (Q i) := by
  unfold forestHomTestMass
  simp only [sum_div]
  exact sum_comm

theorem forest_hom_mass_sub (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (Q R : (ForestPosition t→X)→ℝ) :
    forestHomTestMass H G t (fun g=>Q g-R g)=forestHomTestMass H G t Q-forestHomTestMass H G t R := by
  simp only [forestHomTestMass,sub_div,sum_sub_distrib]

theorem forest_hom_mass_add (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (Q R : (ForestPosition t→X)→ℝ) :
    forestHomTestMass H G t (fun g=>Q g+R g)=forestHomTestMass H G t Q+forestHomTestMass H G t R := by
  simp only [forestHomTestMass,add_div,sum_add_distrib]

theorem forest_hom_mass_clean (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) :
    forestHomTestMass H G t (forestChordCleanTest G t F)=forestCleanJointMass H G t F := by
  classical
  unfold forestHomTestMass forestChordCleanTest forestCleanJointMass
  simp only [Equiv.symm_apply_apply,ite_div,one_div,zero_div,←sum_filter,sum_const,nsmul_eq_mul]
  ring

/-- Paying a uniform legitimate alias-witness upper bound yields the
cleaning loss for the actual original hom expectation, summed over
both endpoint directions and every possible template neighbor. -/
theorem forest_hom_cleaning_bill (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t))
    (B : ℕ) (hB : ∀ v,(forestTemplateNeighbors t v).card≤B)
    (e : ℝ) (he : 0≤e)
    (hAlias : ∀ c∈F,∀ r : Bool,∀ z∈forestTemplateNeighbors t (if r then c.1 else c.2),
      forestHomTestMass H G t (fun g=>forestChordContamination G t F g c z r)≤e) :
    forestHomTestMass H G t (forestChordEdgesTest G t F) -
      forestCleanJointMass H G t F ≤ (2*F.card*B:ℝ)*e := by
  classical
  rw [←forest_hom_mass_clean,←forest_hom_mass_sub]
  have hu := forest_hom_mass_mono H G t _ _ (forest_chord_contamination_pointwise G t F)
  rw [forest_hom_mass_sum] at hu
  refine hu.trans ?_
  calc
    _ ≤ ∑ _c∈F,(2*(B:ℝ)*e) := by
      apply sum_le_sum
      intro c hc
      rw [forest_hom_mass_add,forest_hom_mass_sum,forest_hom_mass_sum]
      have h1 : (∑ z∈forestTemplateNeighbors t c.2,
          forestHomTestMass H G t (fun g=>forestChordContamination G t F g c z false))≤(B:ℝ)*e := by
        calc
          _ ≤ ∑ _z∈forestTemplateNeighbors t c.2,e := sum_le_sum (fun z hz=>hAlias c hc false z hz)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB c.2) he
      have h2 : (∑ z∈forestTemplateNeighbors t c.1,
          forestHomTestMass H G t (fun g=>forestChordContamination G t F g c z true))≤(B:ℝ)*e := by
        calc
          _ ≤ ∑ _z∈forestTemplateNeighbors t c.1,e := sum_le_sum (fun z hz=>hAlias c hc true z hz)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB c.1) he
      linarith
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
end
end JSP960.CriticalQuery.FixedSample
