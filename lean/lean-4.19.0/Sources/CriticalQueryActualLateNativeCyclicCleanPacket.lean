module

public import CriticalQueryActualLateNativeCyclicPacketBounds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def NativeCyclicCleanPacket (G : SimpleGraph V) (K : Finset ℕ) (L : ℝ)
    (w : ForestCorePacket V) : Prop :=
  (∀ C,w C≠none) ∧
  forestCorePacketNonzero w⊆forestCoreCatalogLengths G K ∧
  Set.PairwiseDisjoint (forestCorePacketNonzero w : Set (Finset V)) id ∧
  (∀ A∈forestCorePacketNonzero w,∀ B∈forestCorePacketNonzero w,A≠B→
    ∀ x∈A,∀ y∈B,¬G.Adj x y) ∧ (nativePacketSeed w).card≤L

theorem forest_nonzero_no_overflow_01 (w : ForestCorePacket V) (h : ∀ C,w C≠none) :
    w=forestCorePacket01 (forestCorePacketNonzero w) := by
  funext C
  cases he : w C with
  | none => exact (h C he).elim
  | some a =>
    fin_cases a <;> simp [forestCorePacket01,forestCorePacketNonzero,he]

set_option maxHeartbeats 2700000 in
theorem native_cyclic_clean_packet_probability
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ) (r : ℕ)
    (L R D : ℝ) (hL : 0<L) (hR : 0≤R) (hD : ∀ x,degreeReal G x≤D)
    (hRoot : ∀ x,(∑ C∈univ.filter (fun C=>x∈C),forestCoreNativeActivity G K r C)≤R) :
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    eventProb P (fun w=>¬NativeCyclicCleanPacket G K L w)≤
      (∑ C,(a C)^2)+(Fintype.card V:ℝ)*(1+D)*R^2+(∑ C,(C.card:ℝ)*a C)/L := by
  classical
  intro a P
  let O := fun w : ForestCorePacket V=>∃ C,w C=none
  let I := fun w : ForestCorePacket V=>∃ C∉forestCoreCatalogLengths G K,w C≠some 0
  let Dg := (univ : Finset V).image (fun x=>(x,x))
  let E := Dg∪literalInducedPairs G univ
  let B := fun w : ForestCorePacket V=>∃ xy∈E,∃ i j,i≠j∧xy.1∈i∧xy.2∈j∧w i≠some 0∧w j≠some 0
  let S := fun w : ForestCorePacket V=>L<(nativePacketSeed w).card
  have hE : (E.card:ℝ)≤(Fintype.card V:ℝ)*(1+D) := by
    have hDg : Dg.card=Fintype.card V := by
      unfold Dg
      rw [card_image_of_injective _ (fun x y h=>congrArg Prod.fst h),card_univ]
    have hB := card_union_le Dg (literalInducedPairs G univ)
    have hB' : (E.card:ℝ)≤(Fintype.card V:ℝ)+(literalInducedPairs G univ).card := by
      rw [←hDg]
      exact_mod_cast hB
    have hChart : (literalInducedPairs G univ).card=
        ∑ x : V,(neighbors G x).card := by
      unfold literalInducedPairs
      rw [card_filter]
      rw [univ_product_univ,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      unfold neighbors hostHits
      rw [card_filter]
    refine hB'.trans ?_
    rw [hChart,Nat.cast_sum,mul_add,mul_one]
    apply add_le_add_right
    refine (sum_le_sum (s:=(univ : Finset V)) (fun x _=>hD x)).trans_eq ?_
    simp
  have hBad : ∀ w,¬NativeCyclicCleanPacket G K L w→O w∨I w∨B w∨S w := by
    intro w hf
    by_contra! hd
    have hNone : ∀ C,w C≠none := fun C h=>hd.1 ⟨C,h⟩
    have hc : forestCorePacketNonzero w⊆forestCoreCatalogLengths G K := by
      intro C h
      by_contra h'
      exact hd.2.1 ⟨C,h',(mem_filter.mp h).2⟩
    apply hf
    refine ⟨hNone,hc,?_,?_,le_of_not_gt hd.2.2.2⟩
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      apply hd.2.2.1
      exact ⟨(x,x),mem_union_left _ (mem_image_of_mem _ (mem_univ x)),i,j,hij,hx,hy,
        (mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
    · intro i hi j hj hij x hx y hy ha
      apply hd.2.2.1
      have hp : (x,y)∈literalInducedPairs G univ :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,ha⟩
      exact ⟨(x,y),mem_union_right _ hp,i,j,hij,hx,hy,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  have hO := forest_packet_overflow_tail a (forest_core_native_activity_nonneg G K r)
  have hI := native_cyclic_packet_outside_catalogue_zero G K r
  have hB := forest_packet_weighted_two_root_bad (id : Finset V→Finset V)
    a (forest_core_native_activity_nonneg G K r) E R hR hRoot
  have hS := forest_packet_seed_size_tail (id : Finset V→Finset V)
    a (forest_core_native_activity_nonneg G K r) L hL
  have hU : eventProb P (fun w=>O w∨I w∨B w∨S w)≤
      eventProb P O+eventProb P I+eventProb P B+eventProb P S := by
    unfold eventProb
    simp only [←sum_add_distrib]
    apply sum_le_sum
    intro w _
    by_cases hO : O w <;> by_cases hI : I w <;> by_cases hB : B w <;> by_cases hS : S w <;>
      simp [hO,hI,hB,hS,P.nonneg w,show P.mass w≤P.mass w+P.mass w by linarith [P.nonneg w]]
    linarith [P.nonneg w]
  have h := (eventProb_mono P _ _ hBad).trans hU
  change eventProb P O≤_ at hO
  change eventProb P I=0 at hI
  change eventProb P B≤_ at hB
  change eventProb P S≤(∑ i : Finset V,(i.card:ℝ)*a i)/L at hS
  have hB' := hB.trans (mul_le_mul_of_nonneg_right hE (sq_nonneg R))
  linarith only [h,hO,hI,hB',hS]

#print axioms native_cyclic_clean_packet_probability
end
end JSP960.CriticalQuery.FixedSample

