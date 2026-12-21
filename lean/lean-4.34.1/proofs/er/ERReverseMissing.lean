module

public import ERReverseBill
@[expose] public section

/-! A legal change from a wildcard to a hard letter is transmitted
at a child only if the other children miss both the introduced
colour and a distinct output colour. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

theorem put_other (i : Fin (n+1)) (j : Fin n) (x : Option (Fin k)) (w : Word k n) :
    without (put i x w) (i.succAbove j) = eraseNamed x (without w j) := by
  ext c
  simp only [without,mem_filter,mem_univ,true_and,Fin.forall_iff_succAbove i]
  have hi : i ≠ i.succAbove j := (i.succAbove_ne j).symm
  have eq (a : Fin n) : i.succAbove a = i.succAbove j ↔ a = j :=
    Fin.succAbove_right_injective.eq_iff
  cases x <;> simp [put,hi,eq,eraseNamed,ne_comm]

theorem hard_legal (i : Fin (n+1)) (x : Option (Fin k)) (b : Fin k)
    (ok : compatible x (some b) = 1) (w : Word k n)
    (hit : readLetter x (physicalMissing w) ≠ 0) :
    ∃ c, b ≠ c ∧ c ∈ physicalMissing w := by
  have h := output_live i x (some b) w
  rw [ok,one_mul,missing_put,eraseNamed] at h
  have nz : (physicalMissing w).erase b ≠ ∅ := by
    intro he
    simp [he,ER.live] at h
    exact hit h.symm
  obtain ⟨c,hc⟩ := ne_empty_iff_nonempty.mp nz
  exact ⟨c,(mem_erase.mp hc).1.symm,(mem_erase.mp hc).2⟩

theorem transmission (i : Fin (n+1)) (j : Fin n) (b : Fin k) (w : Word k n)
    (legal' : ∃ c, b ≠ c ∧ c ∈ physicalMissing w)
    (ne : outgoing (put i none w) (i.succAbove j) ≠ outgoing (put i (some b) w) (i.succAbove j)) :
    ∃ c, b ≠ c ∧ b ∈ without w j ∧ c ∈ without w j ∧
      outgoing (put i none w) (i.succAbove j) = none ∧
      outgoing (put i (some b) w) (i.succAbove j) = some c := by
  have hb : b ∈ without w j := by
    by_contra hb
    apply ne
    simp only [outgoing,put_other,eraseNamed,erase_eq_of_notMem hb]
  obtain ⟨a,ha,ma⟩ := legal'
  have ea : a ∈ without w j :=
    mem_filter.mpr ⟨mem_univ _,fun t _ => (mem_missing _ _).mp ma t⟩
  have old : outgoing (put i none w) (i.succAbove j) = none := by
    cases e : outgoing (put i none w) (i.succAbove j) with
    | none => rfl
    | some c =>
      have h := (outgoing_iff _ _ _).mp e
      rw [put_other,eraseNamed] at h
      rw [h,mem_singleton] at hb ea
      exact (ha (hb.trans ea.symm)).elim
  rw [old] at ne
  cases e : outgoing (put i (some b) w) (i.succAbove j) with
  | none => exact (ne e.symm).elim
  | some c =>
    have h := (outgoing_iff _ _ _).mp e
    rw [put_other,eraseNamed] at h
    have hc := mem_erase.mp (show c ∈ (without w j).erase b by rw [h]; simp)
    exact ⟨c,hc.1.symm,hb,hc.2,old,rfl⟩

#print axioms transmission
end Response.ERLower.WordKernel
