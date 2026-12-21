module

public import CriticalQueryTrueResidualForestNativeCorePlantedWalk
public import CriticalQueryTrueResidualForestCycleTrace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_seeded_exact_reach_occupation (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (k : ℕ) (hk : k≤(univ\K).card) (q : ℝ) (hq : 0≤q)
    (hRates : (k:ℝ)/((univ\K).card:ℝ)≤q) (f : V→ℝ) (hf : ∀ x,0≤f x) :
    sliceMean (univ\K) k (fun S=>∑ z : V,if forestSeedReachable G (K∪S) K z then f z else 0)≤
      ∑ j∈range (Fintype.card V+1),∑ x∈K,
        q^j*forestKernelIterate univ (forestAdjMatrix G) f j x := by
  classical
  let P := (univ : Finset V)\K
  let M := Fintype.card V+1
  let good (x : V) (j : ℕ) (w : List V) := (x::w).Nodup ∧ w.toFinset⊆P
  let W (j : ℕ) (x : V) := (forestWalkTail G univ x j).filter (good x j)
  let e (x : V) (w : List V) := forestWalkTailEnd x w
  let g (S : Finset V) := ∑ j∈range M,∑ x∈K,∑ w∈W j x,if w.toFinset⊆S then f (e x w) else 0
  have hAdd (S : Finset V) (hS : S⊆P) :
      (∑ z : V,if forestSeedReachable G (K∪S) K z then f z else 0)≤g S := by
    let L (z : V) := ∑ j∈range M,∑ x∈K,∑ w∈W j x,
      if e x w=z ∧ w.toFinset⊆S then f z else 0
    have hpoint (z : V) : (if forestSeedReachable G (K∪S) K z then f z else 0)≤L z := by
      by_cases h : forestSeedReachable G (K∪S) K z
      · rw [if_pos h]
        obtain ⟨x,hx,j,hj,w,hw,hN,hSeg,he⟩ :=
          forest_seed_reach_has_fresh_simple_tape G univ K S (subset_univ _) hS z h
        have hJM : j∈range M := mem_range.mpr (by simpa [M] using Nat.lt_succ_of_le hj)
        have hwW : w∈W j x := mem_filter.mpr ⟨hw,hN,hSeg.trans hS⟩
        have hS1 (j : ℕ) (x : V) :
            0≤∑ w∈W j x,if e x w=z ∧ w.toFinset⊆S then f z else 0 :=
          sum_nonneg (fun w _=>by split <;> simp [hf])
        have hS2 (j : ℕ) :
            0≤∑ x∈K,∑ w∈W j x,if e x w=z ∧ w.toFinset⊆S then f z else 0 :=
          sum_nonneg (fun x _=>hS1 j x)
        calc
          _ ≤ ∑ w'∈W j x,if e x w'=z ∧ w'.toFinset⊆S then f z else 0 := by
            have hh := single_le_sum (f:=fun w'=>if e x w'=z ∧ w'.toFinset⊆S then f z else 0)
              (fun w' _=>by dsimp only; split <;> simp [hf]) hwW
            dsimp only at hh
            have hE : e x w=z := he
            rwa [if_pos ⟨hE,hSeg⟩] at hh
          _ ≤ ∑ x'∈K,∑ w'∈W j x',if e x' w'=z ∧ w'.toFinset⊆S then f z else 0 :=
            single_le_sum (fun x' _=>hS1 j x') hx
          _ ≤ _ := single_le_sum (fun j' _=>hS2 j') hJM
      · rw [if_neg h]
        exact sum_nonneg (fun j _=>sum_nonneg (fun x _=>sum_nonneg (fun w _=>by split <;> simp [hf])))
    have heq : (∑ z : V,L z)=g S := by
      unfold L g
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases hw : w.toFinset⊆S
      · simpa only [hw,and_true,if_true,mem_univ,eq_comm (a:=e x w)] using
          (sum_ite_eq' (s:=(univ : Finset V)) (a:=e x w) (b:=f))
      · simp [hw]
    exact (sum_le_sum (fun z _=>hpoint z)).trans_eq heq
  have hE :
      sliceMean P k (fun S=>∑ z : V,if forestSeedReachable G (K∪S) K z then f z else 0)≤sliceMean P k g := by
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun S hS=>hAdd S (mem_powersetCard.mp hS).1
  refine hE.trans ?_
  unfold g
  rw [sliceMean_sum]
  apply sum_le_sum
  intro j _
  rw [sliceMean_sum]
  apply sum_le_sum
  intro x _
  rw [sliceMean_sum]
  have hEach (w : List V) (hw : w∈W j x) :
      sliceMean P k (fun S=>if w.toFinset⊆S then f (e x w) else 0)≤q^j*f (e x w) := by
    obtain ⟨hm,hn,hsub⟩ := mem_filter.mp hw
    have hJ : w.toFinset.card=j := by
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mp hn).2]
      exact (forestWalkTail_mem G univ x j w hm).1
    have hI := all_positive_slice_le w.toFinset P k hsub hk
    rw [hJ] at hI
    have hh := hI.trans (pow_le_pow_left₀ (by positivity) hRates j)
    have he : (fun S : Finset V=>if w.toFinset⊆S then f (e x w) else 0)=
        fun S=>(if w.toFinset⊆S then (1:ℝ) else 0)*f (e x w) := by
      funext S; split <;> ring
    rw [he]
    unfold sliceMean at hh ⊢
    rw [←sum_mul]
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right hh (hf (e x w))
  calc
    _ ≤ ∑ w∈W j x,q^j*f (e x w) := sum_le_sum hEach
    _ ≤ ∑ w∈forestWalkTail G univ x j,q^j*f (e x w) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _=>mul_nonneg (pow_nonneg hq _) (hf _))
    _ = _ := by rw [←mul_sum]; exact congrArg (fun P=>q^j*P) (forest_walk_tail_endpoint_sum G univ x f j)

theorem forest_seeded_averaged_occupation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) :
    pathMean P (fun ω=>sliceMean (univ\K ω) (k ω)
      (fun S=>∑ z : V,if forestSeedReachable G (K ω∪S) (K ω) z then f z else 0))≤
        4*R*(∑ x : V,f x)/(1-nu) := by
  classical
  let M := Fintype.card V+1
  let A := forestAdjMatrix G
  let r := fun x : V=>pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)
  have hMass : (pathMean P (fun ω=>∑ j∈range M,∑ x∈K ω,
      q^j*forestKernelIterate univ A f j x)) =
      ∑ j∈range M,∑ x : V,r x*q^j*forestKernelIterate univ A f j x := by
    unfold pathMean
    have h0 (ω : Ω) : P.mass ω*(∑ j∈range M,∑ x∈K ω,q^j*forestKernelIterate univ A f j x) =
        ∑ j∈range M,P.mass ω*(∑ x∈K ω,q^j*forestKernelIterate univ A f j x) := by rw [mul_sum]
    simp_rw [h0]
    rw [sum_comm (s:=(univ : Finset Ω)) (t:=range M)]
    apply sum_congr rfl
    intro j _
    have hE (ω : Ω) : (∑ x∈K ω,q^j*forestKernelIterate univ A f j x) =
        ∑ x : V,if x∈K ω then q^j*forestKernelIterate univ A f j x else 0 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [hE,mul_sum]
    rw [sum_comm (s:=(univ : Finset Ω)) (t:=(univ : Finset V))]
    apply sum_congr rfl
    intro x _
    unfold r pathMean
    rw [sum_mul,sum_mul]
    apply sum_congr rfl
    intro ω _
    by_cases h : x∈K ω <;> simp [h,mul_assoc]
  calc
    _ ≤ pathMean P (fun ω=>∑ j∈range M,∑ x∈K ω,q^j*forestKernelIterate univ A f j x) := by
      unfold pathMean
      exact sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left
        (forest_seeded_exact_reach_occupation G (K ω) (k ω) (hk ω) q hq (hRates ω) f hf)
          (P.nonneg ω)
    _ = _ := hMass
    _ ≤ _ := forest_planted_root_degree_occupation A q lam nu R φ f r hq hlam hν hν₁
      (fun x y=>by unfold A forestAdjMatrix; split <;> positivity) (forest_adj_matrix_symm G)
      hφ hev hf hR hRoot M

#print axioms forest_seeded_averaged_occupation
#print axioms forest_seeded_exact_reach_occupation
end
end JSP960.CriticalQuery.FixedSample
