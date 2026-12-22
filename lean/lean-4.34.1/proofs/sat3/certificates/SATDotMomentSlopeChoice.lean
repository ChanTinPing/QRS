module

public import Response.SAT.Arm
@[expose] public section

/-! Piecewise slope disclosure is a single bounded Borel function.
Membership convention is closed on the right for the first hit. A
selected breakpoint uses that strip's own four-corner data. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory
open Response.ER (UnitInterval)

structure SlopeStrip where
  left : ℝ
  right : ℝ
  slope : ℝ

def Chain (hi : ℝ) : ℝ → List SlopeStrip → Prop
  | lo,[] => lo=hi
  | lo,c::cs => c.left=lo ∧ lo<c.right ∧ Chain hi c.right cs

def slopeChoice (u : UnitInterval) : List SlopeStrip → ℝ
  | [] => 0
  | c::cs => if u.val≤c.right then c.slope else slopeChoice u cs

theorem slope_borel (cs : List SlopeStrip) : Measurable (fun u => slopeChoice u cs) := by
  induction cs with
  | nil => simpa only [slopeChoice] using (measurable_const : Measurable (fun _ : UnitInterval => (0:ℝ)))
  | cons c cs ih =>
    simp only [slopeChoice]
    exact Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const)
      measurable_const ih

theorem slope_bounded {cs : List SlopeStrip} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ c ∈ cs, |c.slope| ≤ L) (x : UnitInterval) :
    |slopeChoice x cs| ≤ L := by
  induction cs with
  | nil => simpa [slopeChoice] using hL
  | cons c cs ih =>
    simp only [slopeChoice]
    split_ifs
    · exact hc c List.mem_cons_self
    · exact ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))

theorem slope_select {cs : List SlopeStrip} {lo hi : ℝ} (hC : Chain hi lo cs)
    (hne : cs ≠ []) (u : UnitInterval) (h₀ : lo ≤ u.val) (h₁ : u.val ≤ hi) :
    ∃ c ∈ cs, c.left ≤ u.val ∧ u.val ≤ c.right ∧ slopeChoice u cs=c.slope := by
  induction cs generalizing lo with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    obtain ⟨ha,hb,hc⟩ := hC
    by_cases hh : u.val ≤ c.right
    · exact ⟨c,List.mem_cons_self,by rwa [ha],hh,by simp only [slopeChoice,ite_eq_left hh]⟩
    · have h₃ : cs ≠ [] := by
        rintro rfl
        have zz : c.right=hi := hc
        exact hh (h₁.trans_eq zz.symm)
      obtain ⟨d,hd,hu,dv,hv⟩ := ih hc h₃ (le_of_not_ge hh)
      exact ⟨d,List.mem_cons_of_mem _ hd,hu,dv,by simp only [slopeChoice,ite_eq_right hh,hv]⟩

#print axioms slope_borel
#print axioms slope_select
end Response.SATSign.DotMoment
