module

public import ERReportPhysicalOutward
public import ERReportOrbitStock
@[expose] public section
/-! Convert the real prefix's physical stock band to the conditional
outward estimate. Deleting the named root can remove at most one
socket from its symbol class. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A}
  (R : Finset S) (r : S) (hr : r ∈ R) (k : A → ℕ)

omit [Fintype A] in
include hr in
theorem named_erase_colour_count (a : A) :
    slotCount (Sum.elim (fun s : OldSlots R => w s.val)
      (fun j : SiblingSlots R r => w j.val)) a + (if w r = a then 1 else 0) = slotCount w a := by
  let U := OldSlots R ⊕ SiblingSlots R r
  let f : U → A := Sum.elim (fun s : OldSlots R => w s.val) (fun j : SiblingSlots R r => w j.val)
  let e := splitPhysical R r hr
  have h : slotCount (Sum.elim f (fun _ : Unit => w r)) a = slotCount w a := by
    unfold slotCount
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv e (fun i => ?_)
    rcases i with ((s|j)|u) <;> rfl
  rw [slotCount_sum] at h
  have single : slotCount (fun _ : Unit => w r) a = if w r = a then 1 else 0 := by
    unfold slotCount
    rw [Fintype.card_subtype]
    by_cases ea : w r = a <;> simp [ea]
  rw [single] at h
  exact h

include hr in
theorem physical_after_named_outward_floor
    [Nonempty (Pool rev w (pinnedStock k (fun _ : Unit => w r)))]
    [Nonempty (RootedPhysical (rev := rev) (w := w) r k)]
    (hrev : Function.Involutive rev) {H L : ℝ}
    (hL : 0 < L) (hk : ∀ a, (k a:ℝ) ≤ H) (hN : ∀ a, L + 1 ≤ (slotCount w a:ℝ)) :
    1 - prob (after (Probe.uniform (Pool rev w (pinnedStock k (fun _ : Unit => w r))))
      (keep (fun P => P.val.Hole r))) (keep (siblingsLeave R r k)) ≤
      (Fintype.card (SiblingSlots R r):ℝ) * ((H+Fintype.card (SiblingSlots R r))/L) := by
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans (hk (w r))
  refine physical_after_named_outward R r hr k hrev (fun j => ?_)
  have count := named_erase_colour_count (w := w) R r hr (w j.val)
  let N₁ := slotCount (Sum.elim (fun s : OldSlots R => w s.val)
      (fun j : SiblingSlots R r => w j.val)) (w j.val)
  have hcut : N₁ + (if w r = w j.val then (1:ℕ) else 0) = slotCount w (w j.val) := count
  have hrm : ((if w r = w j.val then (1:ℕ) else 0):ℝ) ≤ 1 := by split <;> norm_num
  have castCut : (N₁:ℝ) + ((if w r = w j.val then (1:ℕ) else 0):ℝ) = (slotCount w (w j.val):ℝ) := by
    exact_mod_cast hcut
  have low : L ≤ (N₁:ℝ) := by linarith only [castCut,hrm,hN (w j.val)]
  change _ ≤ (N₁:ℝ) * _
  have pr : 0 ≤ (H+Fintype.card (SiblingSlots R r))/L := by positivity
  calc
    _ ≤ H+Fintype.card (SiblingSlots R r) := by linarith only [hk (w j.val)]
    _ = L * ((H+Fintype.card (SiblingSlots R r))/L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right low pr

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.physical_after_named_outward_floor
