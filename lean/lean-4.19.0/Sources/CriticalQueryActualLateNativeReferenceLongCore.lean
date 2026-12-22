module

public import CriticalQueryActualLateNativeReferenceCyclicPin
public import CriticalQueryActualLateNativeLongCoreRead
public import CriticalQueryReferenceERLaw
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Long-cycle debt for the actual finite triangle-free reference:
start with the independent physical Bernoulli edges, and pay the
no-triangle denominator only once. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

def referenceCycleMasks {r m : ℕ} (e : Fin (m+1)↪Fin r) : Finset (Finset (Fin r)) :=
  univ.image (fun i=>{e i,e (i+1)})

theorem reference_cycle_mask_card {r m : ℕ} (hm : 3≤m+1) (e : Fin (m+1)↪Fin r) :
    (referenceCycleMasks e).card=m+1 := by
  classical
  have hTwo : (2:Fin (m+1))≠0 := by
    intro h
    have h' := congrArg Fin.val h
    change 2%(m+1)=(0:Fin (m+1)).val at h'
    rw [Fin.val_zero,Nat.mod_eq_of_lt (show 2<m+1 by omega)] at h'
    omega
  unfold referenceCycleMasks
  rw [card_image_of_injective _ ?_,card_univ,Fintype.card_fin]
  intro i j h
  change ({e i,e (i+1)} : Finset (Fin r))={e j,e (j+1)} at h
  have hi : e i∈({e j,e (j+1)} : Finset (Fin r)) := h ▸ mem_insert_self _ _
  have hj : e j∈({e i,e (i+1)} : Finset (Fin r)) := h.symm ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with hi|hi
  · exact e.injective hi
  rcases hj with hj|hj
  · exact (e.injective hj).symm
  · exfalso
    have h1 := e.injective hi
    have h2 := e.injective hj
    have h3 : i+(2:Fin (m+1))=i := by
      calc
        i+2 = (i+1)+1 := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          rw [Fin.val_add]
          change 2%(m+1)=(1%(m+1)+1%(m+1))%(m+1)
          rw [Nat.mod_eq_of_lt (show 1<m+1 by omega)]
        _ = j+1 := by rw [←h2]
        _ = i := h1.symm
    exact hTwo (add_left_cancel (show i+2=i+0 by simpa only [add_zero] using h3))

theorem native_reference_nonforest_is_long
    (r M : ℕ) (x : Finset (Fin r)→Bool) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    let F := nativeReferenceCycleBitsRead r x
    let C := nativeLabelledCycleKey r K F
    ¬nativeCycleOutsideAcyclic r C F →
    ∃ m ∈ (range (r+1)).filter (fun m=>M<m+1 ∧ 3≤m+1),
      ∃ e : Fin (m+1)↪Fin r, allPresent (referenceCycleMasks e) x := by
  classical
  intro K F C h
  let S := (univ : Finset (Fin r))\C.1
  let f : ↥S↪Fin r := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨D,hD⟩ := native_nonforest_has_chordless_support _ h
  have hD₀ : forestChordlessCycleSupport (nativeGraphOfPairs F) (D.map f) :=
    native_chordless_support_embedding_map _ f D hD
  obtain ⟨m,hm,e,hA,hB,hE⟩ := hD₀
  have hCard : (D.map f).card=m+1 := by
    rw [←hE,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  have hM : M<m+1 := by
    by_contra! hsmall
    have hCata : D.map f∈forestCoreCatalogLengths (nativeGraphOfPairs F) K := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,⟨m,hm,e,hA,hB,hE⟩⟩
      rw [hCard]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩
    have hMem : e 0∈D.map f := hE ▸ mem_image_of_mem e (mem_univ 0)
    obtain ⟨y,hy,he⟩ := mem_map.mp hMem
    have hX : e 0∈C.1 := mem_filter.mpr ⟨mem_univ _,
      ⟨D.map f,hCata,e 0,hMem,Reachable.rfl⟩⟩
    have hNo : (f y)∉C.1 := (mem_sdiff.mp y.property).2
    exact hNo (he.symm ▸ hX)
  have hr : m+1≤r := by
    have h' := card_le_univ (D.map f)
    rw [hCard,Fintype.card_fin] at h'
    exact h'
  refine ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hM,hm⟩,e,?_⟩
  intro S hS
  obtain ⟨i,-,rfl⟩ := mem_image.mp hS
  have hJe := hA i
  change (nativeGraphOfPairs (nativeReferenceCycleBitsRead r x)).Adj _ _ at hJe
  rw [native_reference_cycle_pair_graph] at hJe
  exact hJe.2.2.2

set_option maxHeartbeats 2800000 in
theorem native_reference_long_core_before_veto (r M : ℕ) (q : ℝ)
    (hq : 0≤q) (h1 : q≤1) (hSub : (r:ℝ)*q<1) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    eventProb (bitField (E:=Finset (Fin r)) q hq h1) (fun x=>
      let F := nativeReferenceCycleBitsRead r x
      ¬nativeCycleOutsideAcyclic r (nativeLabelledCycleKey r K F) F)≤
      ((r:ℝ)*q)^(M+1)/(1-(r:ℝ)*q) := by
  classical
  let P := bitField (E:=Finset (Fin r)) q hq h1
  let L := (range (r+1)).filter (fun m=>M<m+1 ∧ 3≤m+1)
  let A := fun m (x : Finset (Fin r)→Bool) => ∃ e : Fin (m+1)↪Fin r,allPresent (referenceCycleMasks e) x
  refine (eventProb_mono P _ (fun x=>∃ m∈L,A m x)
    (fun x h=>native_reference_nonforest_is_long r M x h)).trans ?_
  refine (eventProb_union_le P L A).trans ?_
  have hB : ∀ m∈L,eventProb P (A m)≤((r:ℝ)*q)^(m+1) := by
    intro m hm
    have h3 := (mem_filter.mp hm).2.2
    have hn : Fintype.card (Fin (m+1)↪Fin r)≤r^(m+1) := by
      have ht := Fintype.card_le_of_injective (fun e : Fin (m+1)↪Fin r=>e.toFun)
        (fun f g hh=>Function.Embedding.ext fun k=>congrFun hh k)
      simpa only [Fintype.card_fun,Fintype.card_fin] using ht
    have he := eventProb_union_le P (univ : Finset (Fin (m+1)↪Fin r))
      (fun e=>allPresent (referenceCycleMasks e))
    have hX : (fun x=>∃ i∈(univ : Finset (Fin (m+1)↪Fin r)),allPresent (referenceCycleMasks i) x)=A m := by
      funext x
      simp [A]
    rw [hX] at he
    refine he.trans ?_
    simp only [P,eventProb_all_present,reference_cycle_mask_card h3,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (pow_nonneg hq _)
  let ν := (r:ℝ)*q
  have hν : 0≤ν := by unfold ν; positivity
  refine (sum_le_sum hB).trans ?_
  change (∑ m∈L,ν^(m+1))≤ν^(M+1)/(1-ν)
  let L' := (range (r+1)).image (fun i=>M+1+i)
  have hSub' : L.image (·+1)⊆L' := by
    intro l hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    have hm' := mem_range.mp (mem_filter.mp hm).1
    have hM := (mem_filter.mp hm).2.1
    exact mem_image.mpr ⟨m+1-(M+1),mem_range.mpr (by omega),by omega⟩
  rw [←sum_image (s:=L) (f:=fun j=>ν^j) (g:=fun m=>m+1) (fun a _ b _ h=>by exact Nat.add_right_cancel h)]
  refine (sum_le_sum_of_subset_of_nonneg hSub' (fun i _ _=>by positivity)).trans ?_
  unfold L'
  rw [sum_image (fun a _ b _ h=>by omega)]
  simp_rw [pow_add]
  rw [←mul_sum]
  apply (le_div_iff₀ (sub_pos.mpr hSub)).mpr
  have ht := geom_sum_mul_neg ν (r+1)
  have hT : (∑ j∈range (r+1),ν^j)*(1-ν)≤1 := by linarith only [ht,pow_nonneg hν (r+1)]
  rw [mul_assoc]
  simpa using! mul_le_mul_of_nonneg_left hT (pow_nonneg hν (M+1))

#print axioms native_reference_long_core_before_veto
end
end JSP960.CriticalQuery.FixedSample

