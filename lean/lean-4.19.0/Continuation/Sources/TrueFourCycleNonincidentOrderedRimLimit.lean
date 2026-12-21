module

public import TrueFourCycleNonincidentIndexedLiteralLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology
open Filter
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def labelledOrdinaryRimEdge {n : ℕ} (v : Fin 4→Fin n) (i : Fin 4) : Edge :=
  edge (v i).val (v (i+1)).val

def labelledLiveRimEdges {n : ℕ} (v : Fin 4→Fin n) (b : Fin 4→Bool) : Finset Edge :=
  (Finset.univ.filter fun i=>b i).image (labelledOrdinaryRimEdge v)

theorem labelled_rim_edges_subset {n : ℕ} (v : Fin 4→Fin n) (b : Fin 4→Bool) :
    labelledLiveRimEdges v b⊆
      physicalOrdinaryRim (v 0).val (v 1).val (v 2).val (v 3).val := by
  classical
  intro e hE
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
  fin_cases i <;> simp [labelledOrdinaryRimEdge,physicalOrdinaryRim]
 
/-- Retain all ordered placements as distinct indices, including any
symmetries of the same geometric four-rim. A live pattern records only
four Boolean bits and the queried edge is the first rim. -/
def LabelledNonincidentRimPattern (n L : ℕ) :=
  {z : (Fin 4→Fin n)×(Fin 4→Bool) //
    Function.Injective z.1 ∧ z.2 0=true ∧ (labelledLiveRimEdges z.1 z.2).card=L}

instance labelled_nonincident_rim_patterns_fintype (n L : ℕ) :
    Fintype (LabelledNonincidentRimPattern n L) := by
  unfold LabelledNonincidentRimPattern
  infer_instance

noncomputable def labelledNonincidentRimPatternCell {n L : ℕ} (o : LabelledNonincidentRimPattern n L) :
    NativeNonincidentRimCell n L := by
  let v := o.val.1
  let b := o.val.2
  let live := labelledLiveRimEdges v b
  have hv : Function.Injective (fun i => (v i).val) := fun _ _ h=>o.property.1 (Fin.ext h)
  have hNe (i j : Fin 4) (h : i≠j) : (v i).val≠(v j).val := fun hEq=>h (hv hEq)
  have hE : edge (v 0).val (v 1).val∈live := by
    apply Finset.mem_image.mpr
    refine ⟨0,by simp [o.property.2.1,b],?_⟩
    rfl
  have H := actual_ordinary_rim_supplies_nonincident_cell n (v 0).val (v 1).val (v 2).val (v 3).val
      (v 0).isLt (v 1).isLt (v 2).isLt (v 3).isLt
      (hNe 0 1 (by decide)) (hNe 0 2 (by decide)) (hNe 0 3 (by decide))
      (hNe 1 2 (by decide)) (hNe 1 3 (by decide)) (hNe 2 3 (by decide))
      live (labelled_rim_edges_subset v b) hE
  exact o.property.2.2 ▸ Classical.choose H

theorem native_nonincident_original_ordered_rim_small
    (L : ℕ) (hL : L≤4) (s p : ℕ→ℝ) (hs : ∀ n,s n≤1)
    (c ε : ℝ) (hc : 0≤c) (hε : 0<ε)
    (hp : ∀ᶠ n in atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2)) :
    Tendsto (fun n=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<
          ∑ o : LabelledNonincidentRimPattern n L,(p n)^(4-L)*
            nativeNonincidentCellDebt (labelledNonincidentRimPatternCell o) (s n) h))) atTop (𝓝 0) := by
  apply native_nonincident_indexed_group_small L 16 hL
    (fun n=>LabelledNonincidentRimPattern n L) (fun _=>Finset.univ)
    (fun _=>labelledNonincidentRimPatternCell) ?_ s p hs c ε hc hε hp
  intro n
  have hI := Fintype.card_le_of_injective
    (Subtype.val : LabelledNonincidentRimPattern n L→(Fin 4→Fin n)×(Fin 4→Bool))
    Subtype.val_injective
  simpa [Nat.mul_comm] using hI


/-- For each actual realized prefix, the true Boolean live pattern occurs
in the indexed collection. Allowing smaller patterns in the sum only
enlarges its nonnegative envelope. -/
theorem actual_live_rim_pattern_exact {n : ℕ} (v : Fin 4→Fin n) (g : Graph) :
    labelledLiveRimEdges v (fun i=>decide (labelledOrdinaryRimEdge v i∈g.toFinset)) =
      physicalOrdinaryRim (v 0).val (v 1).val (v 2).val (v 3).val∩g.toFinset := by
  classical
  ext e
  constructor
  · intro he
    refine Finset.mem_inter.mpr ⟨labelled_rim_edges_subset _ _ he,?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact of_decide_eq_true (Finset.mem_filter.mp hi).2
  · intro he
    obtain ⟨hR,hG⟩ := Finset.mem_inter.mp he
    have w :
        e=edge (v 0).val (v 1).val ∨ e=edge (v 1).val (v 2).val ∨
        e=edge (v 2).val (v 3).val ∨ e=edge (v 3).val (v 0).val := by
      simpa only [physicalOrdinaryRim,Finset.mem_insert,Finset.mem_singleton] using hR
    rcases w with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hG⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hG⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hG⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hG⟩,rfl⟩


theorem finite_group_markov_union {H : Type*}
    (Q : OutcomeLaw H) (score : Fin 5→H→ℝ) (b : ℝ) :
    prob Q (fun h=>decide (b<∑ L,score L h))≤
      ∑ L,prob Q (fun h=>decide (b/5<score L h)) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h hh
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  by_cases hH : b<∑ L,score L h
  · obtain ⟨L,hL⟩ : ∃ L : Fin 5,b/5<score L h := by
      by_contra! hNo
      have hh := calc
        ∑ L,score L h ≤ ∑ _L : Fin 5,b/5 := Finset.sum_le_sum fun i _=>hNo i
        _ = b := by simp; ring
      linarith
    have hx := Finset.single_le_sum (s:=Finset.univ) (a:=L)
      (f:=fun i : Fin 5=>bit (decide (b/5<score i h)))
      (by intro i _; dsimp only [bit]; split <;> norm_num) (Finset.mem_univ L)
    simpa [hH,hL,bit] using hx
  · simp only [decide_eq_false hH,bit,if_false]
    apply Finset.sum_nonneg
    intro L _
    split <;> norm_num

/-- All five actual live-count classes together, preserving every
ordered label placement. -/
theorem native_nonincident_original_all_rims_small
    (s p : ℕ→ℝ) (hs : ∀ n,s n≤1) (c ε : ℝ) (hc : 0≤c) (hε : 0<ε)
    (hp : ∀ᶠ n in atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2)) :
    Tendsto (fun n=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<
          ∑ L : Fin 5,∑ o : LabelledNonincidentRimPattern n L.val,(p n)^(4-L.val)*
            nativeNonincidentCellDebt (labelledNonincidentRimPatternCell o) (s n) h))) atTop (𝓝 0) := by
  classical
  let Q (n : ℕ) := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let score (n : ℕ) (L : Fin 5) (h : PrefixTrace (lowerCommonSteps n)) :=
    ∑ o : LabelledNonincidentRimPattern n L.val,(p n)^(4-L.val)*
      nativeNonincidentCellDebt (labelledNonincidentRimPatternCell o) (s n) h
  let limit (n : ℕ) (L : Fin 5) : ℝ :=
    prob (Q n) (fun h=>decide ((ε/5)*(n:ℝ)^(3/2:ℝ)<score n L h))
  have hOne L : Tendsto (fun n=>limit n L) atTop (𝓝 0) :=
    native_nonincident_original_ordered_rim_small L.val (by omega) s p hs c (ε/5) hc
      (by positivity) hp
  have hSum : Tendsto (fun n=>∑ L,limit n L) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun L _=>hOne L)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
  · apply Filter.Eventually.of_forall
    intro n
    unfold prob
    exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((Q n).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num))
  · apply Filter.Eventually.of_forall
    intro n
    have hup := finite_group_markov_union (Q n) (score n) (ε*(n:ℝ)^(3/2:ℝ))
    rw [show ε*(n:ℝ)^(3/2:ℝ)/5=(ε/5)*(n:ℝ)^(3/2:ℝ) by ring] at hup
    exact hup

end
end JSP960.TrueFourCycle
