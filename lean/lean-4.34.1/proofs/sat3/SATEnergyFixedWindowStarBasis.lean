module

public import SATEnergyFixedWindowStarCash
public import SATEnergyStarContract
@[expose] public section

/-! Exactly one variable public type for every pair of Poisson counts,
and one clause public type. Extend the atomic sum by zero elsewhere. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def armTag (z : ℕ × ℕ) := armTicket z.1 z.2
theorem tag_inj : Function.Injective armTag := by
  intro a b h
  have hp := congrArg (fun t => tagCount t true) h
  have hn := congrArg (fun t => tagCount t false) h
  exact Prod.ext (((tagCount_eq ..).1.symm.trans hp).trans (tagCount_eq ..).1)
    (((tagCount_eq ..).2.symm.trans hn).trans (tagCount_eq ..).2)

theorem tbl_charge (h : CountableFixed d Γ) :
    HasSum (fun m => ∑' n,starCharge Γ false (armTicket m n))
      (∑' t,starCharge Γ false t) ∧
    ∀ m, Summable (fun n=>starCharge Γ false (armTicket m n)) := by
  have h0 : ∀ t ∉ Set.range armTag, starCharge Γ false t = 0 := by
    intro t ht
    have hn (i j : ℕ) : armTicket i j ≠ t := fun h => ht ⟨(i,j),h⟩
    have hz : typeRate d false t = 0 := by
      have he := variableByCounts (d:=d) t (fun _=>1)
      simp [hn] at he
      exact (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr he
    simp [starCharge,hz]
  have ha := (star_summable h false).comp_injective tag_inj
  have hh := ha.hasSum
  have hw : (∑' b, (starCharge Γ false ∘ armTag) b) = ∑' t, starCharge Γ false t :=
    Function.Injective.tsum_eq tag_inj (fun t ht => Classical.byContradiction fun hn => ht (h0 t hn))
  rw [hw] at hh
  exact ⟨hh.prod_fiberwise (fun m=>(ha.prod_factor m).hasSum),fun m=>ha.prod_factor m⟩

theorem clause_charge (Γ : SignedReports d) :
    (∑' t,starCharge Γ true t) = starCharge Γ true clauseStamp := by
  apply tsum_eq_single
  intro t ht
  have hz : typeRate d true t = 0 := by
    have he := wordRateClause (d:=d) t (fun _=>1)
    have h0 (w) : wordTicket true (actualClauseSignedWord d w) = clauseStamp := rfl
    simp [atTicket,h0,Ne.symm ht] at he
    exact (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr he
  simp [starCharge,hz]

theorem v_by_counts (f : Written d → ℝ≥0∞) (m n : ℕ) :
    (∑' w,wordRate d false (armTicket m n) w * f ⟨n+m,w⟩) =
      (armCost m * armCost n) * layerBill f m n := by
  refine (variableByCounts (armTicket m n) f).trans ?_
  have he (a b) : armTicket a b = armTicket m n ↔ a = m ∧ b = n := by
    change armTag (a,b) = armTag (m,n) ↔ _
    rw [tag_inj.eq_iff,Prod.mk.injEq]
  rw [tsum_eq_single m,tsum_eq_single n]
  · simp [mul_assoc]
  · intro b hb
    simp [he,hb]
  · intro a ha
    simp [he,ha]

#print axioms tbl_charge
end Response.SATModel.ReverseReport.Cavity
end
