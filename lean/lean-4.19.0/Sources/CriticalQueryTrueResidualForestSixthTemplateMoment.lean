module

public import CriticalQueryTrueResidualForestSixthTemplateCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X Ω : Type*}

def sixPatternEligible (c : Fin 6→Fin 6) : Prop :=
  (∀ i,c i ≤ i) ∧ (∀ i,c (c i)=c i) ∧ ∀ i,c i≠c (i+1)

def sixPatternPool : Finset (Fin 6→Fin 6) := by
  classical
  exact univ.filter sixPatternEligible

theorem sixPatternMass_zero_of_ineligible (H : Finset X) (G : SimpleGraph X) (c : Fin 6→Fin 6)
    (hc : ¬sixPatternEligible c) : sixPatternMass H (forestAdjMatrix G) c=0 := by
  classical
  unfold sixPatternMass
  apply sum_eq_zero
  intro a ha
  have hF := (mem_filter.mp ha).2
  rw [sixWalkWeight_adj]
  by_contra hN
  have h : sixWalkOK G a := by by_contra hn; exact hN (ite_eq_right hn)
  apply hc
  rw [←hF]
  refine ⟨sixCanon_le _,sixCanon_idem _,?_⟩
  intro i hi
  have he := (sixCanon_eq_iff (sixWalkRoles a) _ _).mp hi
  have hg := h i
  rw [he] at hg
  exact G.loopless.irrefl _ hg

theorem sixPatternMass_zero_of_rank (H : Finset X) (G : SimpleGraph X) (c : Fin 6→Fin 6)
    (hc : c≠id) (hRank : ¬(2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5)) :
    sixPatternMass H (forestAdjMatrix G) c=0 := by
  classical
  unfold sixPatternMass
  apply sum_eq_zero
  intro a ha
  have hF := (mem_filter.mp ha).2
  by_contra hn
  have hI : ¬Function.Injective (sixWalkRoles a) := fun h=>hc (hF.symm.trans ((sixCanon_identity_iff _).mpr h))
  have he := six_noninjective_weight_pattern_rank G a hn hI
  exact hRank (hF ▸ he)

theorem forest_sixth_exact_template_sum (H : Finset X) (G : SimpleGraph X) :
    forestClosedSixMass H (forestAdjMatrix G)=∑ c ∈ sixPatternPool,(sixTemplateCount H G c:ℝ) := by
  classical
  rw [forest_closed_six_by_pattern]
  unfold sixPatternPool
  rw [sum_filter]
  apply sum_congr rfl
  intro c hc
  by_cases h : sixPatternEligible c
  · rw [ite_eq_left h]
    exact six_pattern_mass_eq_template_count H G c h.1 h.2.1
  · rw [ite_eq_right h]
    exact sixPatternMass_zero_of_ineligible H G c h

theorem sixPattern_id_eligible : id ∈ sixPatternPool := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun i=>le_rfl,fun i=>rfl,?_⟩
  intro i
  fin_cases i <;> decide

theorem six_pattern_edges_le_six (c : Fin 6→Fin 6) :
    (sixPatternEdges c).card≤6 := by
  unfold sixPatternEdges
  exact (card_image_le).trans (by simp only [card_univ,Fintype.card_fin]; decide)

/-- Genuine expectation decomposition. The main term is the labelled C6;
all other nonzero terms are averaged injective terminal template counts
with rank at most 5, never individual-embedding quenched survival claims. -/
theorem forest_sixth_expected_template_budget (O : Finset Ω) (w : Ω→ℝ) (G : Ω→SimpleGraph X)
    (H : Finset X) (R S : ℝ)
    (hCycle : forestExpect O w (fun o=>(sixTemplateCount H (G o) id:ℝ))≤R)
    (hOther : ∀ c ∈ sixPatternPool,c≠id →
      2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5 →
        forestExpect O w (fun o=>(sixTemplateCount H (G o) c:ℝ))≤S) (hS : 0≤S) :
    forestExpect O w (fun o=>forestClosedSixMass H (forestAdjMatrix (G o)))≤
      R+((sixPatternPool.erase id).card:ℝ)*S := by
  classical
  simp only [forestExpect,forest_sixth_exact_template_sum,mul_sum]
  rw [sum_comm]
  let F := fun c : Fin 6→Fin 6 =>∑ o ∈ O,w o*(sixTemplateCount H (G o) c:ℝ)
  change (∑ c ∈ sixPatternPool,F c)≤_
  rw [←sum_erase_add _ _ sixPattern_id_eligible]
  have hRest : (∑ c ∈ sixPatternPool.erase id,F c)≤((sixPatternPool.erase id).card:ℝ)*S := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro c hc
    obtain ⟨hne,hmem⟩ := mem_erase.mp hc
    by_cases hr : 2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5
    · exact hOther c hmem hne hr
    · have hE : sixPatternEligible c := (mem_filter.mp hmem).2
      have hz : ∀ o,(sixTemplateCount H (G o) c:ℝ)=0 := by
        intro o
        rw [←six_pattern_mass_eq_template_count H (G o) c hE.1 hE.2.1]
        exact sixPatternMass_zero_of_rank H (G o) c hne hr
      simpa [F,hz] using hS
  change F id ≤ R at hCycle
  linarith only [hRest,hCycle]

theorem six_repeated_template_exponent (n ε : ℝ) (v e : ℕ)
    (hn : 1≤n) (hε : 0≤ε) (he : e≤6) (hve : 2*v≤e+5) :
    n^v*(n^(-1/2+ε:ℝ))^e≤n^(5/2+6*ε:ℝ) := by
  have hn0 : 0<n := by linarith
  rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
  apply Real.rpow_le_rpow_of_exponent_le hn
  have hv : (2:ℝ)*(v:ℝ)≤(e:ℝ)+5 := by exact_mod_cast hve
  have he' : (e:ℝ)≤6 := by exact_mod_cast he
  nlinarith only [hv,mul_le_mul_of_nonneg_right he' hε]

end
end JSP960.CriticalQuery.FixedSample
