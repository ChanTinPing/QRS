module

public import TrueFourCycleRestoreRankRemainderEndpoint
public import TrueFourCycleHigherOffInducedCellCode
public import BookPrivateCavitySameMC4Expansion
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

abbrev RestoreDistinctTuple (n : ℕ) :=
  {v : HigherOffTuple n // distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2}

def restore_tuple_equiv (n : ℕ) : (Fin 4 ↪ Fin n) ≃ RestoreDistinctTuple n where
  toFun f := ⟨(f 0,f 1,f 2,f 3),
    f.injective.ne (by decide),f.injective.ne (by decide),f.injective.ne (by decide),
    f.injective.ne (by decide),f.injective.ne (by decide),f.injective.ne (by decide)⟩
  invFun w := ⟨![w.val.1,w.val.2.1,w.val.2.2.1,w.val.2.2.2],by
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := w.property
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] at h
        first
        | contradiction
        | symm at h; contradiction⟩
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv w := by
    apply Subtype.ext
    rfl

theorem restore_cycleFold_sum_embeddings {n : ℕ} (f : Fin n→Fin n→Fin n→Fin n→ℝ) :
    cycleFold f = ∑ e : Fin 4 ↪ Fin n,f (e 0) (e 1) (e 2) (e 3) := by
  let P (v : HigherOffTuple n) := distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2
  let F (v : HigherOffTuple n) := f v.1 v.2.1 v.2.2.1 v.2.2.2
  have hEq : cycleFold f = ∑ v : HigherOffTuple n,if P v then F v else 0 := by
    simp only [cycleFold,Fintype.sum_prod_type,P,F]
  rw [hEq,←sum_filter]
  have hh := Finset.sum_subtype_eq_sum_filter F (s:=Finset.univ) (p:=P)
  rw [←hh,Finset.subtype_univ]
  exact (Equiv.sum_comp (restore_tuple_equiv n) (fun v=>F v.val)).symm

def restoreChordAxisCount {n : ℕ} (G : Graph) (a b c d : Fin n) : ℝ :=
  if edge a.val c.val ∈ G ∧ (∀ i,nativeRimEdges a b c d i ∈ G) then 1 else 0

theorem restore_diamond_seed_mem_eq {n : ℕ} (G : Graph) (e : Fin 4 ↪ Fin n) :
    restoreDiamondSeed e⊆G.toFinset ↔
      edge (e 0).val (e 2).val∈G ∧ (∀ i,nativeRimEdges (e 0) (e 1) (e 2) (e 3) i∈G) := by
  unfold restoreDiamondSeed restoreDiamondTemplate t4PhysicalEdges
  simp only [Finset.image_subset_iff,List.mem_toFinset,mem_insert,mem_singleton]
  constructor
  · intro h
    refine ⟨h (0,2) (by simp),?_⟩
    intro i
    fin_cases i
    · exact h (0,1) (by simp)
    · exact h (1,2) (by simp)
    · exact h (2,3) (by simp)
    · have hh := h (0,3) (by simp)
      simpa only [nativeRimEdges,Matrix.cons_val_succ,Matrix.cons_val_zero,edge_comm] using hh
  · rintro ⟨hA,hR⟩ p hP
    rcases hP with rfl|rfl|rfl|rfl|rfl
    · exact hR 0
    · exact hR 1
    · exact hR 2
    · have hh := hR 3
      simpa only [nativeRimEdges,Matrix.cons_val_succ,Matrix.cons_val_zero,edge_comm] using hh
    · exact hA

theorem restore_ordered_axis_count_exact {n : ℕ} (G : Graph) :
    cycleFold (restoreChordAxisCount (n:=n) G) = restoreDiamondCount (n:=n) G := by
  rw [restore_cycleFold_sum_embeddings]
  unfold restoreDiamondCount literalPositiveCount
  apply sum_congr rfl
  intro e _
  have h := restore_diamond_seed_mem_eq G e
  by_cases hh : restoreDiamondSeed e⊆G.toFinset
  · simp [restoreChordAxisCount,hh,h.mp hh]
  · simp [restoreChordAxisCount,hh,mt h.mpr hh]

theorem restore_actual_two_axes_leading {n : ℕ} (G : Graph) (Amp : ℝ) :
    cycleFold (fun a b c d : Fin n=>Amp*(restoreChordAxisCount G a b c d+
      restoreChordAxisCount G b c d a))=2*restoreDiamondCount (n:=n) G*Amp := by
  rw [restore_two_ordered_diamond_axes,restore_ordered_axis_count_exact]
  ring

end
end JSP960.TrueFourCycle
