module

public import TrueFourCycleOneSupportedCutoffWord
public import RemovalTerminalLawEarly
public import TrueFourCycleSingleGateIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.ChronologicalScan
open Set
noncomputable section

/-- A last-position OFF pivot is excluded by strict time <s, even when
s=1 and its fixed clock is exactly 1. All active retained coordinates
can be compared to the actual ≤s physical scan on their own roster. -/
theorem strict_prior_eq_physical_masked_order
    (full retained : List Offer) (priority clock : Offer→ℝ) (s : ℝ)
    (hFull : full.Nodup) (hRetained : retained.Nodup)
    (hSort : full.Pairwise (fun a b=>priority a<priority b))
    (hClock : Set.InjOn clock {u | u∈retained})
    (hSame : ∀ u∈retained,clock u=priority u)
    (hKept : ∀ u, u∈full ∧ priority u<s ↔ u∈retained ∧ clock u≤s) :
    ChronologicalScan.prior priority s full=openedOrder retained clock s := by
  classical
  let A := ChronologicalScan.prior priority s full
  let B := openedOrder retained clock s
  have hN : A.Nodup := hFull.filter _
  have hM : ∀ u,u∈A↔u∈B := by
    intro u
    change u∈full.filter (fun a=>decide (priority a<s)) ↔ u∈openedOrder retained clock s
    rw [List.mem_filter,decide_eq_true_eq,mem_openedOrder]
    exact hKept u
  have hPerm := (List.perm_ext_iff_of_nodup hN (openedOrder_nodup hRetained clock s)).mpr hM
  let rel (a b : Offer) := priority a<priority b ∨ a=b
  let : Std.Antisymm rel := ⟨by
    intro a b hab hba
    rcases hab with hab|hab
    · rcases hba with hba|hba
      · exact False.elim ((lt_asymm hab) hba)
      · exact hba.symm
    · exact hab⟩
  refine List.Perm.eq_of_pairwise' (r:=rel) ?_ ?_ hPerm
  · exact (hSort.filter _).imp Or.inl
  · apply (openedOrder_sorted hRetained clock hClock s).imp_of_mem
    intro a b ha hb hab
    have hA := hSame a ((mem_openedOrder _ _ _ _).mp ha).1
    have hB := hSame b ((mem_openedOrder _ _ _ _).mp hb).1
    exact Or.inl (by simpa only [hA,hB] using hab)

open scoped Classical

/-- The held-out pivot is the only possible endpoint tie; it is absent
from the OFF roster. This verifies the preceding theorem's membership
interface for the actual one-pivot mask. -/
theorem off_last_prior_kept_iff
    (full : List Offer) (T : Offer) (p : Offer→ℝ) (s : ℝ)
    (hT : p T=1) (hs : s≤1)
    (hNoTie : ∀ v∈full,v≠T → p v≠s) :
    ∀ u,u∈full ∧ p u<s ↔ u∈full.filter (fun v=>decide (v≠T)) ∧ p u≤s := by
  intro u
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hu,ht⟩
    refine ⟨⟨hu,?_⟩,ht.le⟩
    intro he
    subst u
    linarith
  · rintro ⟨⟨hu,huT⟩,hS⟩
    exact ⟨hu,lt_of_le_of_ne hS (hNoTie u hu huT)⟩

end
end JSP960.TrueFourCycle
