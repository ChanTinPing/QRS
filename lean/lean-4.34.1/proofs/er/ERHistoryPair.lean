module

public import ERHistoryEntropy
@[expose] public section

/-! The normalized two-letter experiment at fixed scalar inputs. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

abbrev PairLetters (k : ℕ) := Option (Fin k) × Option (Fin k)
abbrev Scalars := UnitInterval × UnitInterval

theorem omega_total (s t : UnitInterval) :
    (∑ x : PairLetters k, omega hk s t x.1 x.2) = 1 := by
  let p := theta hk s
  let r := theta hk t
  have one (x : Option (Fin k)) :
      (∑ y, p.w x * r.w y * compatible x y) =
      p.w x - (if x = none then 0 else (1-s.val)/k*((1-t.val)/k)) := by
    have eq (y : Option (Fin k)) :
        p.w x*r.w y*compatible x y = p.w x*r.w y -
          if x = none then 0 else if y = x then p.w x*r.w y else 0 := by
      cases x with
      | none => simp [compatible]
      | some a => by_cases h : y = some a <;> simp [compatible,h]
    simp_rw [eq]
    rw [sum_sub_distrib,← mul_sum,r.total,mul_one]
    cases x with
    | none => simp
    | some a =>
      simp only [reduceCtorEq,↓reduceIte,sum_ite_eq',mem_univ]
      rfl
  unfold omega
  rw [← sum_div,div_eq_iff (q_pos hk s t).ne',one_mul,Fintype.sum_prod_type]
  change (∑ x, ∑ y, p.w x * r.w y * compatible x y) = _
  simp_rw [one]
  rw [sum_sub_distrib,p.total,Fintype.sum_option]
  simp only [reduceCtorEq,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_add]
  have nk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold ER.q
  field_simp

def edgeLaw (z : Scalars) : Probe.Law (PairLetters k) where
  w x := omega hk z.1 z.2 x.1 x.2
  nonneg x := div_nonneg (mul_nonneg (mul_nonneg (Probe.Law.nonneg _ _)
    (Probe.Law.nonneg _ _)) (by unfold compatible; split <;> norm_num)) (q_pos hk _ _).le
  total := omega_total hk _ _

theorem edgeLaw_cont (x : PairLetters k) : Continuous (fun z => (edgeLaw hk z).w x) :=
  omega_cont hk x.1 x.2

#print axioms omega_total
end Response.ERLower.WordKernel
