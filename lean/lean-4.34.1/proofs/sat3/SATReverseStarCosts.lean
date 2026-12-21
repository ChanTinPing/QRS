module

public import SATReverseClauseLoop
public import SATReverseVariableInsertLift
@[expose] public section

/-! Reverse perturbation at the variable site. The arm with the
inserted entrance is unchanged everywhere else. On the opposite arm
a signal can change only when both pre-insertion arms were safe. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def clears (x : Fin m → ClausePanel d) := ∀ j,(x j).2=false

theorem clears_read (P : StarPanel d) (s : Bool) :
    previousArmSafe s none (fakeWorld P) ↔ clears (panelArm P s).2 := by
  constructor
  · intro h j
    rw [← fakePath_read]
    apply h j.val
    · change j.val < (originalSignArm (fakeStar P) s).1
      rw [fakeStar_arm]
      exact j.isLt
    · simp
  · intro h j hj _
    change j < (originalSignArm (fakeStar P) s).1 at hj
    rw [fakeStar_arm] at hj
    exact (fakePath_read P s ⟨j,hj⟩).trans (h ⟨j,hj⟩)

theorem clears_insert (x : Fin m → ClausePanel d) (i : Fin (m+1)) (c : ClausePanel d) :
    clears (insertArray x i c) ↔ clears x ∧ c.2=false := by
  have h : ∀ j : Fin m,insertArray x i c (i.succAbove j)=x j := by
    intro j
    have H : (moveLastIndex i).symm (i.succAbove j)=j.castSucc :=
      (moveLastIndex i).symm_apply_eq.mpr (moveLastFun_at_kept i j).symm
    simp only [insertArray,Function.comp_apply,H,Fin.lastCases_castSucc]
  constructor
  · intro hx
    exact ⟨fun j=>by rw [← h j];exact hx _,by rw [← insertArray_self x i c];exact hx _⟩
  · intro hx j
    by_cases e : j=i
    · rw [e,insertArray_self]; exact hx.2
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    rw [h]
    exact hx.1 _

theorem clears_skip (P : StarPanel d) (s : Bool) (j : ℕ) (h : clears (panelArm P s).2) :
    previousArmSafe s (some j) (fakeWorld P) :=
  fun k hk _ => (clears_read P s).mpr h k hk (by simp)

theorem opposite_read (K : HalfReader d) (u : Bool) (x : Fin m → ClausePanel d)
    (y : Fin n → ClausePanel d) (hy : clears y) (j : Fin n) :
    canonical K true (u,armResult false x y j.val) =
      forwardCla K u ((y j).1 (Fin.last d),false) (decide (¬clears x)) := by
  have he : edgeLastClause d (armResult false x y j.val) = ((y j).1 (Fin.last d),false) :=
    Prod.ext (rawFake (Fin.last d) y j)
      ((fakePath_read (flatPanel x y) false j).trans (hy j))
  have hb : (armResult false x y j.val).2.1 = decide (¬clears x) := by
    change decide (¬ previousArmSafe true none (fakeWorld (flatPanel x y)) ∧
      previousArmSafe false (some j.val) (fakeWorld (flatPanel x y))) = _
    simp only [clears_read,clears_skip (flatPanel x y) false j.val hy,and_true]
    rfl
  simp only [canonical,ite_true,he,hb]

theorem own_read (K : HalfReader d) (u : Bool) (x : Fin m → ClausePanel d)
    (y : Fin n → ClausePanel d) (hy : clears y) (j : Fin m) :
    canonical K true (u,armResult true x y j.val) =
      forwardCla K u ((x j).1 (Fin.last d),(x j).2) false := by
  have he : edgeLastClause d (armResult true x y j.val) = ((x j).1 (Fin.last d),(x j).2) :=
    Prod.ext (rawFake (Fin.last d) x j) (fakePath_read (flatPanel x y) true j)
  have hb : (armResult true x y j.val).2.1 = false := by
    change decide (¬ previousArmSafe false none (fakeWorld (flatPanel x y)) ∧
      previousArmSafe true (some j.val) (fakeWorld (flatPanel x y))) = _
    exact decide_eq_false (fun h=>h.1 ((clears_read _ _).mpr hy))
  simp only [canonical,ite_true,he,hb]

def priceAt (K : HalfReader d) (x : Fin m → ClausePanel d)
    (y : Fin n → ClausePanel d) (j : Fin n) : ℝ≥0∞ :=
  if clears x then ENNReal.ofReal (clauseGap K ((y j).1 (Fin.last d))) else 0

theorem priceAt_bound (K : HalfReader d) (u : Bool) (x : Fin m → ClausePanel d)
    (y : Fin n → ClausePanel d) (hy : clears y) (j : Fin n)
    (i : Fin (m+1)) (c c' : ClausePanel d) (h : c.2=false) (h' : c'.2=true) :
    localTV (canonical K true (u,armResult false (insertArray x i c) y j.val))
      (canonical K true (u,armResult false (insertArray x i c') y j.val)) ≤ priceAt K x y j := by
  rw [opposite_read _ _ _ _ hy j, opposite_read _ _ _ _ hy j]
  by_cases hx : clears x
  · simp only [clears_insert,h,h',hx,priceAt,ite_true,not_true_eq_false,
      and_true, Bool.true_eq_false, and_false,not_false_eq_true,decide_true,decide_false]
    exact ENNReal.ofReal_le_ofReal
      (gap_upper (fun s=>forwardCla K s ((y j).1 (Fin.last d),false)) u)
  · simp [clears_insert,hx,priceAt,localTV_refl]

#print axioms priceAt_bound
end Response.SATModel.ReverseReport
