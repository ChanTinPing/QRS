module

public import CriticalQueryTrueResidualForestNativeCoreIntensityStability
public import CriticalQueryActualLateNativeLongCoreBudget
@[expose] public section

/-! To use the lower Janossy estimate near criticality, the *number*
intensity needs less than the seed-mass rate (gap^-1). A deterministic
split pays square-root of the catalogue cutoff without any appeal to
an infinite series or logarithmic singularity. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_cyclic_catalogue_intensity_split
    (G : SimpleGraph V) (K : Finset ℕ) (M L : ℕ)
    (hK : ∀ l∈K,3≤l∧l≤M)
    (q ν T : ℝ) (hq : 0≤q) (hν : 0≤ν) (hν1 : ν≤1) (hT : 0≤T)
    (hTrace : ∀ l∈K,q^l*forestWalkTrace univ (forestAdjMatrix G) l≤T*ν^l) :
    ∑ F∈forestCoreCatalogLengths G K,q^F.card≤
      T*((L+1:ℕ)+(M+1:ℕ)/(L+1:ℝ)) := by
  classical
  rw [forest_core_catalog_lengths_weight]
  let C := fun l=>forestCoreCatalogLength G l
  let f := fun l=>q^l*((C l).card:ℝ)
  have h (l : ℕ) (hl : l∈K) : f l≤T/l := by
    have hp := (hK l hl).1
    have h0 : 0<l := by omega
    have hCard : (C l).filter (fun D=>D.card=l)=C l :=
      filter_eq_self.mpr (fun D hD=>(mem_filter.mp hD).2.1)
    have hA := forest_cycle_support_count_trace G (C l) (fun D hD=>by
      obtain ⟨m,hm,e,hA,_,he⟩ := (mem_filter.mp hD).2.2
      exact ⟨m,hm,e,e.injective,hA,he⟩) (l-1)
    rw [Nat.sub_add_cancel (by omega),hCard] at hA
    have hB := mul_le_mul_of_nonneg_left hA (pow_nonneg hq l)
    have hC := (hTrace l hl).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hν hν1) hT).trans_eq (mul_one _))
    apply (le_div_iff₀ (show (0:ℝ)<l by exact_mod_cast h0)).mpr
    change q^l*(C l).card*(l:ℝ)≤T
    nlinarith only [hB,hC]
  let A := K.filter (fun l=>l≤L)
  let B := K.filter (fun l=>¬l≤L)
  have hA : A.card≤L+1 := by
    have hs : A⊆range (L+1) := by
      intro l hl
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hl).2)
    exact (card_le_card hs).trans_eq (card_range _)
  have hB : B.card≤M+1 := by
    have hs : B⊆range (M+1) := by
      intro l hl
      exact mem_range.mpr (Nat.lt_succ_of_le (hK l (mem_filter.mp hl).1).2)
    exact (card_le_card hs).trans_eq (card_range _)
  have hLo : ∑ l∈A,f l≤T*(L+1:ℕ) := by
    calc
      _ ≤ ∑ _l∈A,T := by
        apply sum_le_sum
        intro l hl
        have hk := (mem_filter.mp hl).1
        refine (h l hk).trans ?_
        have hm : (1:ℝ)≤l := by exact_mod_cast (show 1≤l from (by decide : 1≤3).trans (hK l hk).1)
        simpa using div_le_div_of_nonneg_left hT (show (0:ℝ)<1 by norm_num) hm
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) hT
  have hHi : ∑ l∈B,f l≤T*((M+1:ℕ)/(L+1:ℝ)) := by
    calc
      _ ≤ ∑ _l∈B,T/(L+1:ℝ) := by
        apply sum_le_sum
        intro l hl
        have hk := (mem_filter.mp hl).1
        have hB := (mem_filter.mp hl).2
        refine (h l hk).trans ?_
        apply div_le_div_of_nonneg_left hT (by positivity)
        exact_mod_cast (show L+1≤l by omega)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,show T*((M+1:ℕ)/(L+1:ℝ))=↑(M+1)*(T/(L+1:ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
  change (∑ l∈K,f l)≤_
  rw [←sum_filter_add_sum_filter_not K (fun l=>l≤L) f,mul_add]
  exact add_le_add hLo hHi

#print axioms forest_cyclic_catalogue_intensity_split
end
end JSP960.CriticalQuery.FixedSample

