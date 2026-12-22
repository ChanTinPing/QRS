module

-- Source-only: actual full-off rank and its four adjacent slots by cyclic relabeling.
public import TrueFourCycleAdjacentOccupiedNormalized
public import Mathlib.Logic.Equiv.Fin.Rotate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly Finset
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter
open scoped BigOperators Topology Classical
noncomputable section

theorem adjacent_suffix_partition_reindex {W I : Type*} [Fintype I] [DecidableEq I]
    (Q : OutcomeLaw W) (x : W→I→ℝ) (p : ℝ) (S : Finset I) (e : Equiv.Perm I) :
    suffixPartitionContribution Q (fun w i=>x w (e i)) p S =
      suffixPartitionContribution Q x p (S.map e.toEmbedding) := by
  have hComp : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Finset.mem_compl,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨i,fun hi=>h ⟨i,hi,rfl⟩,rfl⟩
    · rintro ⟨j,hj,hji⟩ ⟨k,hk,hki⟩
      exact hj ((e.injective (hki.trans hji.symm)) ▸ hk)
  unfold suffixPartitionContribution suffixCenteredMoment suffixMarginal
  rw [hComp]
  simp only [Finset.prod_map,Equiv.toEmbedding_apply]

theorem adjacent_native_partition_rotate {n : ℕ} (T : Finset Offer)
    (g : Graph) (p : ℝ) (a b c d : Fin n) (S : Finset (Fin 4)) :
    suffixPartitionContribution (suffixLaw T g) (nativeRimOffReadout T g b c d a) p S =
      suffixPartitionContribution (suffixLaw T g) (nativeRimOffReadout T g a b c d) p
        (S.map (finRotate 4).toEmbedding) := by
  have hCorner : ({b.val,c.val,d.val,a.val}:Finset ℕ)={a.val,b.val,c.val,d.val} := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hInternal (U : Offer) : nativeRimInternal b c d a U = nativeRimInternal a b c d U := by
    unfold nativeRimInternal
    apply Bool.decide_congr
    rw [hCorner]
  have hGraph (r : SuffixRanks T g) :
      nativeRimOffGraph T g b c d a r=nativeRimOffGraph T g a b c d r := by
    unfold nativeRimOffGraph
    simp only [hInternal]
  have hRead : nativeRimOffReadout T g b c d a =
      fun r i=>nativeRimOffReadout T g a b c d r (finRotate 4 i) := by
    funext r i
    unfold nativeRimOffReadout
    rw [hGraph]
    fin_cases i <;> rfl
  rw [hRead]
  exact adjacent_suffix_partition_reindex _ _ _ _ _

def nativeAdjacentOccupiedAllRim (n : ℕ) (g : Graph) (a b c d : Fin n) : ℝ :=
  if distinctCycle a b c d ∧ (edge a.val c.val∈g ∨ edge b.val d.val∈g) then
    nativeRimAdjacentOff (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d
  else 0

theorem adjacent_occupied_four_rotations (n : ℕ) (g : Graph) (a b c d : Fin n) :
    nativeAdjacentOccupiedAllRim n g a b c d =
      nativeAdjacentOccupiedFixedRim n g a b c d +
      nativeAdjacentOccupiedFixedRim n g b c d a +
      nativeAdjacentOccupiedFixedRim n g c d a b +
      nativeAdjacentOccupiedFixedRim n g d a b c := by
  let K (a b c d : Fin n) : Prop :=
    distinctCycle a b c d ∧ (edge a.val c.val∈g ∨ edge b.val d.val∈g)
  have hK (a b c d : Fin n) : K a b c d ↔ K b c d a := by
    unfold K
    rw [distinctCycle_rotate a b c d,edge_comm c.val a.val]
    exact and_congr_right (fun _=>or_comm)
  have hguard₂ := (hK a b c d).trans (hK b c d a)
  have hguard₃ := hguard₂.trans (hK c d a b)
  have h01 : ({0,1}:Finset (Fin 4)).map (finRotate 4).toEmbedding={1,2} := by decide
  have h12 : ({1,2}:Finset (Fin 4)).map (finRotate 4).toEmbedding={2,3} := by decide
  have h23 : ({2,3}:Finset (Fin 4)).map (finRotate 4).toEmbedding={3,0} := by decide
  let T := physicalCompleteOffers n
  let p := nativePrefixMeanDensity n g
  have h₁ := adjacent_native_partition_rotate T g p a b c d ({0,1}:Finset (Fin 4))
  have h₂a := adjacent_native_partition_rotate T g p b c d a ({0,1}:Finset (Fin 4))
  have h₂b := adjacent_native_partition_rotate T g p a b c d ({1,2}:Finset (Fin 4))
  have h₃a := adjacent_native_partition_rotate T g p c d a b ({0,1}:Finset (Fin 4))
  have h₃b := adjacent_native_partition_rotate T g p b c d a ({1,2}:Finset (Fin 4))
  have h₃c := adjacent_native_partition_rotate T g p a b c d ({2,3}:Finset (Fin 4))
  rw [h01] at h₁ h₂a h₃a
  rw [h12] at h₂b h₃b
  rw [h23] at h₃c
  have hPairs : adjacentRimPairs =
      ({{0,1},{1,2},{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₁ : ({0,1}:Finset (Fin 4))∉({{1,2},{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₂ : ({1,2}:Finset (Fin 4))∉({{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₃ : ({2,3}:Finset (Fin 4))∉({{3,0}}:Finset (Finset (Fin 4))) := by decide
  unfold nativeAdjacentOccupiedAllRim nativeAdjacentOccupiedFixedRim
  change (if K a b c d then nativeRimAdjacentOff T g p a b c d else 0)=
    (if K a b c d then _ else 0)+(if K b c d a then _ else 0)+
    (if K c d a b then _ else 0)+(if K d a b c then _ else 0)
  by_cases h : K a b c d
  · simp only [ite_eq_left h,ite_eq_left ((hK a b c d).mp h),ite_eq_left (hguard₂.mp h),ite_eq_left (hguard₃.mp h)]
    unfold nativeRimAdjacentOff
    rw [hPairs,Finset.sum_insert hD₁,Finset.sum_insert hD₂,Finset.sum_insert hD₃,Finset.sum_singleton,
      h₁,h₂a.trans h₂b,h₃a.trans (h₃b.trans h₃c)]
    ring
  · simp only [ite_eq_right h,ite_eq_right (fun hn=>h ((hK a b c d).mpr hn)),
      ite_eq_right (fun hn=>h (hguard₂.mpr hn)),ite_eq_right (fun hn=>h (hguard₃.mpr hn)),add_zero]

theorem adjacent_occupied_full_numerator_eq_four (n : ℕ) (g : Graph) :
    cycleFold (nativeAdjacentOccupiedAllRim n g) = 4*prefixAdjacentOccupiedNumerator n g := by
  have h : nativeAdjacentOccupiedAllRim n g =
      fun a b c d=>nativeAdjacentOccupiedFixedRim n g a b c d+
        rotateF (nativeAdjacentOccupiedFixedRim n g) a b c d+
        rotateF (rotateF (nativeAdjacentOccupiedFixedRim n g)) a b c d+
        rotateF (rotateF (rotateF (nativeAdjacentOccupiedFixedRim n g))) a b c d := by
    funext a b c d
    exact adjacent_occupied_four_rotations n g a b c d
  rw [h]
  exact cycleFold_rots4 _

theorem adjacent_occupied_actual_all_slots_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|cycleFold (nativeAdjacentOccupiedAllRim n (host (physicalCompleteGraph n) w))/
        (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)))|)))
      atTop (𝓝 0) := by
  have h := adjacent_occupied_actual_normalized_tail (ε/4) (by positivity)
  refine h.congr ?_
  intro n
  apply congrArg (prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)))
  funext w
  apply Bool.decide_congr
  rw [adjacent_occupied_full_numerator_eq_four,mul_div_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  let G := host (physicalCompleteGraph n) w
  let z := |prefixAdjacentOccupiedNumerator n G/
    (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n G))|
  change ε/4≤z ↔ ε≤4*z
  rw [mul_comm (4:ℝ) z]
  exact div_le_iff₀ (by norm_num : (0:ℝ)<4)

#print axioms adjacent_occupied_actual_all_slots_tail
end
end JSP960.TrueFourCycle
