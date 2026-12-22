module

public import CriticalQueryActualLateNativeShortestCore
public import CriticalQueryTrueResidualForestRetentionRelative
public import CriticalQueryTrueResidualForestNativeCoreMass
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Long core events under a genuine uniform fixed-quota sample. The
geometric tail uses the *physical hole* trace at the same site rate;
it does not treat residual sites as independent. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeLongCoreEvent (G : SimpleGraph V) (M : ℕ) (A : Finset V) : Prop :=
  ∃ D,forestChordlessCycleSupport G D ∧ M<D.card ∧ D⊆A

theorem native_slice_core_first_moment (G : SimpleGraph V) (M k : ℕ)
    (hk : k≤Fintype.card V) (hk0 : 0<k) :
    let q := (k:ℝ)/Fintype.card V
    sliceMean univ k (fun A=>if nativeLongCoreEvent G M A then (1:ℝ) else 0)≤
      ∑ D∈forestCoreCatalogLengths G ((range (k+1)).filter (M<·)),q^D.card := by
  classical
  intro q
  let C := forestCoreCatalogLengths G ((range (k+1)).filter (M<·))
  let u := fun D : Finset V=>fun A : Finset V=>if D⊆A then (1:ℝ) else 0
  have h (A : Finset V) (hA : A∈(univ : Finset V).powersetCard k) :
      (if nativeLongCoreEvent G M A then (1:ℝ) else 0)≤∑ D∈C,u D A := by
    by_cases hEv : nativeLongCoreEvent G M A
    · obtain ⟨D,hD,hm,hSub⟩ := hEv
      have hK : D.card≤k := (card_le_card hSub).trans_eq (mem_powersetCard.mp hA).2
      have hMem : D∈C := mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,hD⟩
      have hOne : u D A=1 := ite_eq_left hSub
      rw [ite_eq_left (show nativeLongCoreEvent G M A from ⟨D,hD,hm,hSub⟩),←hOne]
      exact single_le_sum (f:=fun D=>u D A) (fun D _=>by dsimp [u]; split <;> norm_num) hMem
    · rw [ite_eq_right hEv]
      exact sum_nonneg (fun D _=>by dsimp [u]; split <;> norm_num)
  have hLe : sliceMean (univ : Finset V) k (fun A=>if nativeLongCoreEvent G M A then (1:ℝ) else 0)≤
      sliceMean univ k (fun A=>∑ D∈C,u D A) := by
    unfold sliceMean
    exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)
  refine hLe.trans ?_
  rw [sliceMean_sum]
  apply sum_le_sum
  intro D hD
  have hDk := (mem_range.mp (mem_filter.mp (mem_filter.mp hD).2.1).1)
  rw [forest_slice_exact_retention _ _ k (subset_univ D) (by omega) (by simpa using hk)]
  rw [card_univ]
  exact (forest_retention_relative_bounds _ k D.card hk0 (by omega) hk).2

set_option maxHeartbeats 2400000 in
theorem native_slice_core_long_trace_budget (G : SimpleGraph V) (M k : ℕ)
    (hk : k≤Fintype.card V) (hk0 : 0<k)
    (C ν : ℝ) (hC : 0≤C) (hν : 0≤ν) (hν1 : ν<1)
    (hTr : ∀ l>M,((k:ℝ)/Fintype.card V)^l*forestWalkTrace univ (forestAdjMatrix G) l≤C*ν^l) :
    sliceMean (univ : Finset V) k (fun A=>if nativeLongCoreEvent G M A then (1:ℝ) else 0)≤
      C*ν^(M+1)/(1-ν) := by
  classical
  let q := (k:ℝ)/Fintype.card V
  let L := (range (k+1)).filter (M<·)
  have hq : 0≤q := by unfold q; positivity
  have hA := native_slice_core_first_moment G M k hk hk0
  dsimp only at hA
  refine hA.trans ?_
  change (∑ D∈forestCoreCatalogLengths G L,q^D.card)≤_
  rw [forest_core_catalog_lengths_weight]
  have ht : ∀ l∈L,q^l*(forestCoreCatalogLength G l).card≤C*ν^l := by
    intro l hl
    have hL := (mem_filter.mp hl).2
    have h0 : 0<l := by omega
    have hSub : (forestCoreCatalogLength G l).filter (fun D=>D.card=l)=forestCoreCatalogLength G l :=
      filter_eq_self.mpr (fun D hD=>(mem_filter.mp hD).2.1)
    have h := forest_cycle_support_count_trace G (forestCoreCatalogLength G l)
      (fun D hD=>by
        obtain ⟨m,hm,e,hA,_,he⟩ := (mem_filter.mp hD).2.2
        exact ⟨m,hm,e,e.injective,hA,he⟩) (l-1)
    rw [Nat.sub_add_cancel (by omega),hSub] at h
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hq l)
    have ht := hTr l hL
    have h1 : (1:ℝ)≤l := by exact_mod_cast h0
    have hp : 0≤q^l*((forestCoreCatalogLength G l).card:ℝ) := by positivity
    have hM := mul_le_mul_of_nonneg_right h1 hp
    nlinarith only [h',ht,hM]
  refine (sum_le_sum ht).trans ?_
  have hRe : (∑ l∈L,C*ν^l)≤C*ν^(M+1)*(∑ j∈range (k+1),ν^j) := by
    rw [mul_sum]
    have hImg : L⊆(range (k+1)).image (fun i=>M+1+i) := by
      intro x hx
      have hb := (mem_filter.mp hx).2
      have hl := mem_range.mp (mem_filter.mp hx).1
      exact mem_image.mpr ⟨x-(M+1),mem_range.mpr (by omega),by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hImg (fun i _ _=>by positivity)).trans_eq ?_
    rw [sum_image (fun a _ b _ h=>by omega)]
    apply sum_congr rfl
    intro x _
    rw [pow_add,mul_assoc]
  refine hRe.trans ?_
  apply (le_div_iff₀ (sub_pos.mpr hν1)).mpr
  have hOne : (∑ j∈range (k+1),ν^j)*(1-ν)≤1 := by
    have ht := geom_sum_mul_neg ν (k+1)
    linarith only [ht,pow_nonneg hν (k+1)]
  calc
    _ = (C*ν^(M+1))*((∑ j∈range (k+1),ν^j)*(1-ν)) := by ring
    _ ≤ C*ν^(M+1) := by simpa using mul_le_mul_of_nonneg_left hOne (show 0≤C*ν^(M+1) by positivity)

#print axioms native_slice_core_long_trace_budget
end
end JSP960.CriticalQuery.FixedSample

