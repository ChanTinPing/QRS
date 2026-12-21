module

public import ERReportOldBand
public import ERReportLateOldBudget
@[expose] public section

/-! Turn the actual fresh-independent old tape/short-census band into the
relative bucket control required by the real paid-report frame. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S W : Type} [Fintype A] [Fintype S] {rev : A → A} {n : ℕ}

theorem stock_sum_is_physical_holes {w : S → A} (P : Pairing rev w) :
    (∑ a, P.stock a) = Fintype.card {i : S // P.Hole i} := by
  let E : (Σ a, P.Supply a) ≃ {i : S // P.Hole i} :=
    { toFun := fun a => ⟨a.2.val,a.2.property.2⟩
      invFun := fun i => ⟨w i.val,⟨i.val,rfl,i.property⟩⟩
      left_inv := by rintro ⟨s,x,h,e⟩; subst s; rfl
      right_inv := fun _ => rfl }
  have same := Fintype.card_congr E
  rwa [Fintype.card_sigma] at same

theorem pre_cut_pool_holes (w : S → A) (invol : Function.Involutive rev)
    (requests : Fin n → A) (fit : ∀ s, orbitDemand rev (requestCensus rev requests) s ≤ slotCount w s)
    (P : Pool rev w (preCutStock w (requestCensus rev requests))) :
    Fintype.card {i : S // P.val.Hole i} = Fintype.card S - 2*n := by
  have ok : Nonempty (BlankOrder rev w requests) := by
    apply (has_attachment _ _).mpr
    intro s
    rw [all_slots_blank,← orbitDemand_actual_list rev invol requests]
    exact fit s
  let d := Classical.choice ok
  let Q := sewBlank invol d
  have eq : Q.stock = P.val.stock := by
    rw [P.property]
    funext s
    have b := (Pairing.blank rev w).sew_stock d invol s
    change demand rev (asks rev requests) s + Q.stock s = _ at b
    rw [all_slots_blank,← orbitDemand_actual_list rev invol requests] at b
    unfold preCutStock
    change orbitDemand rev (requestCensus rev requests) s+Q.stock s = slotCount w s at b
    omega
  have total := blank_hole_count invol d
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at total
  rw [← stock_sum_is_physical_holes Q,eq,stock_sum_is_physical_holes] at total
  omega

variable (R : Finset S) (words : W → S → A) (p : Probe.Law A)

set_option maxHeartbeats 600000 in
/-- This is a pre-attachment relative stock bound on the same real old
matching, for its exact number of physical holes. The room hypothesis
is discharged by `old_band_common_room` on the old-only guard. -/
theorem old_band_relative_stock (invol : Function.Involutive rev)
    {a : ℝ} (x : W × (Fin n → A))
    (hx : oldBandEvent (rev:=rev) R words p a x)
    (fit : ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (words x.1)) s)
    (hr : 2*n < Fintype.card (OldSlots R))
    (Q : Pool rev (keptWord R (words x.1)) (preCutStock (keptWord R (words x.1))
      (requestCensus rev x.2))) :
    ∀ s, |(Q.val.stock s:ℝ)/(Fintype.card {i : OldSlots R // Q.val.Hole i}:ℝ) - p.w s| ≤
      2*a/((Fintype.card (OldSlots R)-2*n:ℕ):ℝ) := by
  intro s
  rw [pre_cut_pool_holes _ invol x.2 fit]
  let H : ℕ := Fintype.card (OldSlots R)-2*n
  have hH : 0 < (H:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  rw [div_sub' hH.ne',abs_div,abs_of_pos hH,div_le_div_iff_of_pos_right hH]
  have hs := abs_le.mp (hx.1 s)
  have hd := abs_le.mp (hx.2 s)
  have eq : (Q.val.stock s:ℝ) = (slotCount (keptWord R (words x.1)) s:ℝ) -
      (orbitDemand rev (requestCensus rev x.2) s:ℝ) := by
    rw [congrFun Q.property s,preCutStock,Nat.cast_sub (fit s)]
  have h : (H:ℝ) = (Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ) := by
    unfold H
    rw [Nat.cast_sub hr.le]
  rw [eq,h]
  exact abs_le.mpr ⟨by nlinarith only [hs.1,hd.2],by nlinarith only [hs.2,hd.1]⟩

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.pre_cut_pool_holes
#print axioms Response.ERLower.ReportFixed.old_band_relative_stock
