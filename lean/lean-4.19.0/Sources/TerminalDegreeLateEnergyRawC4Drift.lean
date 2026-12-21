module

public import TerminalDegreeLateEnergyThinSameMC4MotifMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section
variable {R E : Type*} [DecidableEq E]

def rawRimRoster (R₀ : Finset R) (rim : R→Finset E) (G : Finset E) : Finset R :=
  R₀.filter (fun r=>rim r⊆G)

def rawRimAtEdge (R₀ : Finset R) (rim : R→Finset E) (G : Finset E) (j : E) : ℕ :=
  ((rawRimRoster R₀ rim G).filter (fun r=>j∈rim r)).card

def rawRimDoubleHit (R₀ : Finset R) (rim : R→Finset E) (G T : Finset E) : ℕ :=
  ((rawRimRoster R₀ rim G).filter (fun r=>(T∩rim r).card=2)).card

theorem raw_rim_loss_exact_two_hit (R₀ : Finset R) (rim : R→Finset E) (G T : Finset E)
    (hTwo : ∀ r∈rawRimRoster R₀ rim G,(T∩rim r).card≤2) :
    ((rawRimRoster R₀ rim G).card:ℝ)-((rawRimRoster R₀ rim (G\T)).card:ℝ)=
      (∑ j∈T,(rawRimAtEdge R₀ rim G j:ℝ))-(rawRimDoubleHit R₀ rim G T:ℝ) := by
  classical
  let Rg := rawRimRoster R₀ rim G
  have hEq : rawRimRoster R₀ rim (G\T) = Rg.filter (fun r=>(T∩rim r).card=0) := by
    ext r
    simp only [Rg,rawRimRoster,mem_filter,card_eq_zero]
    constructor
    · rintro ⟨hR,h⟩
      refine ⟨⟨hR,fun e he=>(mem_sdiff.mp (h he)).1⟩,?_⟩
      ext e
      simp only [not_mem_empty,iff_false]
      intro he
      exact (mem_sdiff.mp (h (mem_inter.mp he).2)).2 (mem_inter.mp he).1
    · rintro ⟨⟨hR,hG⟩,hempty⟩
      exact ⟨hR,fun e he=>mem_sdiff.mpr ⟨hG he, fun hT=>by
        have H := mem_inter.mpr ⟨hT,he⟩
        rw [hempty] at H
        simp at H⟩⟩
  have hCard (S : Finset R) (p : R→Prop) [DecidablePred p] :
      ((S.filter p).card:ℝ)=∑ r∈S,if p r then (1:ℝ) else 0 := by
    rw [sum_ite,_root_.Finset.sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  have hDouble : (rawRimDoubleHit R₀ rim G T:ℝ) =
      ∑ r∈Rg,if (T∩rim r).card=2 then (1:ℝ) else 0 := by
    exact hCard Rg _
  have hInc (r : R) : (∑ j∈T,if j∈rim r then (1:ℝ) else 0) = ((T∩rim r).card:ℝ) := by
    rw [sum_ite,_root_.Finset.sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
  have hFirst :
      (∑ j∈T,(rawRimAtEdge R₀ rim G j:ℝ))=∑ r∈Rg,((T∩rim r).card:ℝ) := by
    simp only [rawRimAtEdge,hCard]
    rw [sum_comm]
    exact sum_congr rfl (fun r _=>hInc r)
  rw [hEq,hCard,hFirst,hDouble]
  change (Rg.card:ℝ)-_ = _
  rw [←show (∑ _ ∈ Rg,(1:ℝ))=(Rg.card:ℝ) by simp [nsmul_eq_mul]]
  simp only [←sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have h := hTwo r hr
  interval_cases hh : (T∩rim r).card <;> norm_num [hh]

/-- Summing over the genuine admissible triangle roster: the first term is
edge closure weighted by its live triangle multiplicity, the second is the
one-unit correction for every (triangle, cycle) pair sharing two rim edges. -/
theorem raw_rim_uniform_deletion_generator {Δ : Type*} [DecidableEq Δ]
    (C : Finset Δ) (take : Δ→Finset E) (R₀ : Finset R) (rim : R→Finset E) (G : Finset E)
    (hTwo : ∀ t∈C,∀ r∈rawRimRoster R₀ rim G,(take t∩rim r).card≤2) :
    (∑ t∈C,(((rawRimRoster R₀ rim G).card:ℝ)-((rawRimRoster R₀ rim (G\take t)).card:ℝ)))/(C.card:ℝ)=
      ((∑ t∈C,∑ j∈take t,(rawRimAtEdge R₀ rim G j:ℝ))-
        ∑ t∈C,(rawRimDoubleHit R₀ rim G (take t):ℝ))/(C.card:ℝ) := by
  rw [←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  exact raw_rim_loss_exact_two_hit R₀ rim G (take t) (hTwo t ht)

#print axioms raw_rim_uniform_deletion_generator
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
