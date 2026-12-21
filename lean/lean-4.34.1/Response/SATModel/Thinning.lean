module

public import Response.SATModel.Seed
public import Response.SATModel.Strict
@[expose] public section

/-!
# Common-rate comparison

A Poisson intensity is represented by more frequent possible warnings,
one of which may do nothing. This is a law identity including the null
atom, not a comparison of polynomial truncations.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {P Q : Law} {d e : ℝ}

def idle : Law := ⟨Measure.dirac SAT.fullValue, inferInstance⟩
def padded (d : ℝ) (P : Law) := blend idle P (d/7)

theorem idle_live : Alive idle := by
  constructor
  · simp [idle,SAT.fullValue]
  · change Integrable SATSign.invValue (Measure.dirac SAT.fullValue)
    exact integrable_dirac (by simp)

theorem idle_moment (n : ℕ) : moment idle n = 1 := by simp [moment,idle,SAT.fullValue]

theorem pad_pos (hd : d ∈ Band) : 0 < d := lt_of_lt_of_le (by norm_num) hd.1

theorem pad_rate (hd : d ∈ Band) : d/7 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith only [pad_pos hd], by linarith only [hd.2]⟩

theorem pad_alive (hp : Alive P) (d : ℝ) : Alive (padded d P) :=
  idle_live.blend_all hp _

theorem idle_arm (hd : d ∈ Band) (P : Law) : arm 7 (padded d P) = arm d P := by
  apply moment_ext
  intro n
  rw [arm_moment (by norm_num),arm_moment (pad_pos hd).le,padded,
    moment_blend (pad_rate hd),idle_moment]
  congr 1
  ring

theorem pad_spectrum (hd : d ∈ Band) (hp : Alive P) :
    spectrum (padded d P) = (d/7) • spectrum P := by
  apply coord_ext
  intro n
  rw [coord_smul,spectrum_coord (pad_alive hp d),spectrum_coord hp,padded]
  rw [integral_blend (pad_rate hd)
    (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))]
  simp [idle,SAT.fullValue]

theorem pad_ledger (hd : d ∈ Band) (P : Law) : ledger 7 (padded d P) = ledger d P := by
  rw [ledger,fullField,idle_arm hd]; rfl

theorem pad_state (hd : d ∈ Band) (P : Law) : state 7 (padded d P) = state d P := by
  rw [state,idle_arm hd]; rfl

theorem rate_near (hd : d ∈ Band) (he : e ∈ Band) (hp : Alive P) :
    ‖state e P - state d P‖ ≤ |e-d| * ‖spectrum P‖ := by
  have h := state_near (pad_alive hp d) (pad_alive hp e) (by norm_num : (0:ℝ)≤7)
  rw [pad_state he,pad_state hd,movement,pad_spectrum hd hp,pad_spectrum he hp,
    ← sub_smul,norm_smul,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)] at h
  linarith

theorem rate_tangent (hd : d ∈ Band) (he : e ∈ Band) (hp : Alive P) (hq : Alive Q) :
    2 * ⟪state d P, e • spectrum Q - d • spectrum P⟫ ≤ ledger e Q - ledger d P := by
  have h := (ledger_tangents (pad_alive hp d) (pad_alive hq e) (by norm_num : (0:ℝ)≤7)).1
  rw [pad_state hd,pad_ledger hd,pad_ledger he,movement,pad_spectrum hd hp,
    pad_spectrum he hq,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  linarith

theorem warning_size (hp : P ∈ Box) : ‖spectrum (warning P)‖ ≤ 3 := by
  have hs := Upper.moment_summable hp.2.1
  have ht := hs.tsum_le_of_sum_range_le (power_budget.mpr hp.2)
  have hr := (hasSum_nat_add_iff' 1 (f:=moment P)).2 hs.hasSum
  simp only [Finset.sum_range_one,moment_zero] at hr
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← real_inner_self_eq_norm_sq]
  apply le_trans _ (show (∑' n,moment P n) - 1 ≤ 3^2 by linarith)
  refine hasSum_le (fun n => ?_) (coord_inner _ _) hr
  rw [warning_coord hp.2.1,vector_coord hp.2.1,← sq,← pow_mul]
  exact (div_le_self (pow_nonneg (moment_mem P _).1 _) (by simp)).trans
    (pow_le_of_le_one (moment_mem _ _).1 (moment_mem _ _).2 (by decide))

theorem steady_motion (hd : d ∈ Band) (he : e ∈ Band) (hs : Screen d)
    (hp : P ∈ Box) (hq : Q ∈ Box) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q) :
    gridWeight.size (vector Q - vector P) ≤ 27 * |e-d| := by
  have hc := hs.contract hd hp hq
  rw [hx] at hc
  have ht := (rate_near hd he (alive_warning hq.2.1)).trans
    (mul_le_mul_of_nonneg_left (warning_size hq) (abs_nonneg _))
  simp only [state,update_warning,hy] at ht
  have ho := gridWeight.size_add (vector Q - vector (SAT.scalar d Q))
    (vector (SAT.scalar d Q)-vector P)
  rw [sub_add_sub_cancel] at ho
  linarith only [ho,ht,hc,chart_bound (vector Q - vector (SAT.scalar d Q)),abs_nonneg (e-d)]

#print axioms rate_tangent
#print axioms steady_motion
end Response.SATModel.Field
