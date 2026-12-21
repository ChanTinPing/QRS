module

public import CriticalQueryTrueResidualForestNativeCoreBridgeTape
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_root_weight_from_return (G : SimpleGraph V) (K : Finset ℕ) (M : ℕ)
    (hK : ∀ j∈K,3≤j ∧ j≤M)
    (q lam nu B : ℝ) (φ : V→ℝ) (hq : 0≤q) (hl : 0<lam) (hν : nu=q*lam)
    (hν₁ : nu<1) (hB : 0≤B) (hφ : ∀x,φ x≠0)
    (x : V)
    (hRet : ∀ j≥3,forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom x) j x≤B) :
    forestBridgeRootWeight (forestCoreCatalogLengths G K) q x ≤ B/(1-nu) := by
  classical
  let S := forestCoreCatalogLengths G K
  have hS (F : Finset V) (hF : F∈S) : forestCycleSupport G F := by
    obtain ⟨m,hm,e,hA,_,he⟩ := (mem_filter.mp hF).2.2
    exact ⟨m,hm,e,e.injective,hA,he⟩
  let I := (range M).filter fun j=>j+1∈K
  have hBound (F : Finset V) (hF : F∈S) : F.card-1∈I := by
    have h := (mem_filter.mp hF).2.1
    have h' := hK _ h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(show F.card-1+1=F.card by omega) ▸ h ⟩
  unfold forestBridgeRootWeight
  change (∑ F∈S,q^F.card*(if x∈F then 1 else 0))≤_
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=I) (g:=fun F=>F.card-1) hBound]
  have hν0 : 0≤nu := hν ▸ (mul_nonneg hq hl.le)
  have h (j : ℕ) (hj : j∈I) : (∑ F ∈ S.filter (fun F=>F.card-1=j),
      q^F.card*(if x∈F then (1:ℝ) else 0)) ≤ B*nu^j := by
    have hj3 := (hK _ (mem_filter.mp hj).2).1
    have hEq : S.filter (fun F=>F.card-1=j) = S.filter (fun F=>F.card=j+1) := by
      ext F
      simp only [mem_filter]
      constructor
      · rintro ⟨hF,he⟩
        have := (hK _ (mem_filter.mp hF).2.1).1
        exact ⟨hF,by omega⟩
      · rintro ⟨hF,he⟩
        exact ⟨hF,by omega⟩
    rw [hEq]
    have hL : (∑ F ∈ S.filter (fun F=>F.card=j+1), q^F.card*(if x∈F then (1:ℝ) else 0)) =
        q^(j+1)*((S.filter (fun F=>F.card=j+1∧x∈F)).card:ℝ) := by
      rw [sum_congr rfl (fun F hF=>by rw [(mem_filter.mp hF).2]),←mul_sum]
      congr 1
      rw [←filter_filter]
      rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl
      intro F _
      by_cases ht : x∈F <;> simp [ht]
    rw [hL]
    refine (forest_cycle_support_uniform_root_weight G S hS q lam φ hq hl.ne' hφ j x).trans ?_
    rw [←hν]
    calc
      _ ≤ nu^(j+1)*B := mul_le_mul_of_nonneg_left (hRet _ hj3) (pow_nonneg hν0 _)
      _ ≤ B*nu^j := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hν0 hν₁.le
        (show j≤j+1 by omega)) hB).trans_eq (mul_comm _ _)
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum]
  have hI : I⊆range M := filter_subset _ _
  have H := (sum_le_sum_of_subset_of_nonneg hI (fun j _ _=>pow_nonneg hν0 j)).trans
    (forest_cycle_geometric_sum nu hν0 hν₁ M)
  exact (mul_le_mul_of_nonneg_left H hB).trans_eq (by ring)

theorem forest_any_core_bridge_from_return (G : SimpleGraph V) (K : Finset ℕ) (M L : ℕ)
    (hK : ∀ j∈K,3≤j ∧ j≤M)
    (q lam nu B : ℝ) (φ : V→ℝ) (hq : 0<q) (hq₁ : q≤1) (hl : 0<lam)
    (hν : nu=q*lam) (hν₁ : nu<1) (hB : 0≤B)
    (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hRet : ∀ x j,3≤j → forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom x) j x≤B) :
    eventProb (bitField q hq.le hq₁)
      (fun w=>∃ j<L,∃ z : ForestBridgeWitness V j,
        forestBridgeTapeOK G (forestCoreCatalogLengths G K) z ∧ allPresent (forestBridgeTapeSites z) w)≤
    4*(Fintype.card V:ℝ)*B^2/(q*(1-nu)^3) := by
  have h := forest_any_bridge_tape_prob G (forestCoreCatalogLengths G K) q lam nu φ (B/(1-nu))
    hq hq₁ hl hν hν₁ hφ hev
    (fun x=>forest_root_weight_from_return G K M hK q lam nu B φ hq.le hl hν hν₁
      hB (fun y=>ne_of_gt (by have := (hφ y).1; linarith)) x (hRet x)) L
  refine h.trans_eq ?_
  rw [div_pow,←mul_div_assoc,div_div,←mul_assoc,mul_comm ((1-nu)^2) q,mul_assoc]
  rw [show q*(1-nu)^2*(1-nu)=q*(1-nu)^3 by rw [pow_succ _ 2,mul_assoc]]

#print axioms forest_any_core_bridge_from_return
#print axioms forest_root_weight_from_return
end
end JSP960.CriticalQuery.FixedSample
