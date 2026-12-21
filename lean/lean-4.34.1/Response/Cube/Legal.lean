module

public import Response.Cube.Schedules
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Sequential
variable {d : ℕ} {s K : Finset (Edge d)}

def legal (s : Finset (Edge d)) :=
  univ.filter fun e => e ∉ s ∧ Free (insert e s)

theorem allowed {e : Edge d} : e ∈ legal s ↔ e ∉ s ∧ Free (insert e s) :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- Expected payoff after at most N successful additions. Average
over exactly the legal missing edges at every step. -/
def expected (f : Finset (Edge d) → ℝ) : ℕ → Finset (Edge d) → ℝ
  | 0, s => f s
  | N+1, s => if legal s = ∅ then f s else
      (∑ e ∈ legal s, expected f N (insert e s)) / (legal s).card

variable (f : Finset (Edge d) → ℝ)

theorem stopped (h : legal s = ∅) (N : ℕ) : expected f N s = f s := by
  cases N <;> simp [expected,h]

theorem law (sub : legal s ⊆ K) (N : ℕ) :
    ∑ e ∈ K, (if e ∈ legal s then expected f N (insert e s) else expected f (N+1) s) =
      K.card * expected f (N+1) s := by
  let w := expected f (N+1) s
  let v := fun e => expected f N (insert e s)
  have bal : (∑ e ∈ legal s, v e) = (legal s).card * w := by
    by_cases h : legal s = ∅
    · simp [h]
    have ne : ((legal s).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp h)
    unfold w v
    rw [expected,ite_eq_right h,mul_div_cancel₀ _ ne]
  have eq : K.filter (· ∈ legal s) = legal s := by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
  have zero : (∑ e ∈ K, if e ∈ legal s then v e - w else 0) = 0 := by
    rw [← sum_filter,eq,sum_sub_distrib,bal,sum_const,nsmul_eq_mul,sub_self]
  calc
    _ = ∑ e ∈ K, ((if e ∈ legal s then v e - w else 0) + w) := by
      apply sum_congr rfl
      intro e _
      split <;> simp [v,w]
    _ = _ := by rw [sum_add_distrib,zero,zero_add,sum_const,nsmul_eq_mul]

theorem average (sub : legal s ⊆ K) (dis : Disjoint s K) (N : ℕ) (enough : K.card ≤ N) :
    ∑ l ∈ lists K, f (l.foldl step s) = K.card.factorial * expected f N s := by
  induction K using Finset.strongInductionOn generalizing s N with
  | _ K ih =>
    by_cases h : K = ∅
    · subst K
      rw [stopped f (Subset.antisymm sub (empty_subset _))]
      simp [lists]
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    cases N with
    | zero => omega
    | succ N =>
      rw [split K (ne_empty_iff_nonempty.mp h)]
      have each (e : Edge d) (he : e ∈ K) :
          ∑ l ∈ lists (K.erase e), f ((e :: l).foldl step s) =
            ((K.card-1).factorial:ℝ) *
             (if e ∈ legal s then expected f N (insert e s) else expected f (N+1) s) := by
        have size := card_erase_of_mem he
        have rem := disjoint_of_subset_right (erase_subset e K) dis
        simp only [List.foldl_cons]
        by_cases ok : e ∈ legal s
        · rw [ite_eq_left ok,show step s e = insert e s from ite_eq_left (allowed.mp ok).2,← size]
          apply ih _ (erase_ssubset he)
          · intro a ha
            obtain ⟨no,free⟩ := allowed.mp ha
            have ne : a ≠ e := fun eq => no (mem_insert.mpr (.inl eq))
            have missing : a ∉ s := fun x => no (mem_insert_of_mem x)
            exact mem_erase.mpr ⟨ne,sub (allowed.mpr
              ⟨missing,free_subset free (insert_subset_insert _ (subset_insert _ _))⟩)⟩
          · exact disjoint_insert_left.mpr ⟨notMem_erase _ _,rem⟩
          · omega
        · have bad : ¬Free (insert e s) :=
            fun yes => ok (allowed.mpr ⟨disjoint_right.mp dis he,yes⟩)
          rw [ite_eq_right ok,show step s e = s from ite_eq_right bad,← size]
          exact ih _ (erase_ssubset he) (fun _ ha => mem_erase.mpr
            ⟨fun eq => ok (eq ▸ ha),sub ha⟩) rem _ (by omega)
      rw [sum_congr rfl each,← mul_sum,law f sub]
      have fact : K.card.factorial = K.card * (K.card-1).factorial := by
        simpa only [Nat.sub_add_cancel pos] using Nat.factorial_succ (K.card-1)
      rw [fact,Nat.cast_mul]
      ring

end Response.Cube.Sequential
