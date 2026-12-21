module

public import CriticalQueryCausalMaximalPaths
@[expose] public section

/-! The recent s generations occupy a short suffix of the *actual*
archived FIFO tape. Hence old marks are indeed determined before the
selected private-walk cut, including old marks that used auxiliary coins. -/
namespace JSP960.CriticalQuery.FIFO
open Finset FixedSample Predictable
noncomputable section
variable {V : Type*}

private theorem length_flatten_le_of_batches (ys : List (List V)) (W : ℕ)
    (h : ∀ b∈ys,b.length≤W) : ys.flatten.length≤ys.length*W := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have ha := h a List.mem_cons_self
    have hb := ih (fun b hb=>h b (List.mem_cons_of_mem a hb))
    omega

theorem actual_archive_late_generation_cut {Q : Queue V} (C : CohortBook Q)
    (tape : List (Option (V×List V))) (s W : ℕ) (hC : componentBatches C=trailingPops [] tape)
    (hW : ArchiveWidthCap C W) :
    ∃ old : List (Option (V×List V)),
      tape=old++(((C.history.take s).reverse).flatten++C.scanned).map some ∧
      tape.length-old.length≤(s+1)*W ∧
      ∀ j, j+(s+1)*W<tape.length→j<old.length := by
  let a := (C.history.take s).reverse
  let b := (C.history.drop s).reverse
  have hHist : C.history.reverse=b++a := by
    unfold a b
    rw [←List.reverse_append,List.take_append_drop]
  obtain ⟨start,hStart⟩ := trailing_pops_suffix tape
  let old := start++(b.flatten.map some)
  have he : tape=old++(a.flatten++C.scanned).map some := by
    rw [hStart,←hC,componentBatches,hHist,List.flatten_append,List.map_append]
    simp [old,List.append_assoc]
  have hW' (t : ℕ) (ht : t≤C.history.length) :
      ((cohortFull C.seed (C.history.drop t)).length:ℝ)≤W := Nat.cast_le.mpr (hW t ht)
  have hG : ∀ grp,(grp=C.scanned ∨ grp∈C.history)→grp.length≤W :=
    fun grp hg=>Nat.cast_le.mp (real_cohort_group_length_le C (W:ℝ) hW' grp hg)
  have hA : a.flatten.length≤s*W := by
    have ht : a.length≤s := by simp only [a,List.length_reverse,List.length_take]; exact min_le_left _ _
    refine (length_flatten_le_of_batches a W (fun z hz=>?_)).trans (Nat.mul_le_mul_right W ht)
    exact hG z (Or.inr ((List.mem_of_mem_take) (List.mem_reverse.mp hz)))
  have hS : C.scanned.length≤W := hG _ (Or.inl rfl)
  have hLen : tape.length=old.length+a.flatten.length+C.scanned.length := by
    calc
      tape.length=(old++(a.flatten++C.scanned).map some).length := congrArg List.length he
      _=_ := by simp only [List.length_append,List.length_map,Nat.add_assoc]
  have hm : tape.length-old.length≤(s+1)*W := by
    rw [Nat.add_mul,one_mul]
    omega
  refine ⟨old,he,hm,fun j hj=>?_⟩
  rw [Nat.add_mul,one_mul] at hj
  omega

#print axioms actual_archive_late_generation_cut
end
end JSP960.CriticalQuery.FIFO
