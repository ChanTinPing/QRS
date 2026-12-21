module

public import ERReversePast
@[expose] public section

/-! Marginal weight of a half symbol in the cavity experiment.
The edge weight lies between one and two times the product on
compatible pairs. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def letterProb (P : ER.Law) (i : Option (Fin k)) :=
  ∫ u, (theta hk u).w i ∂P.toMeasure

theorem letter_int (P : ER.Law) (i : Option (Fin k)) :
    Integrable (fun u => (theta hk u).w i) P.toMeasure :=
  (theta_cont hk i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem letter_nn (P : ER.Law) (i : Option (Fin k)) : 0 ≤ letterProb hk P i :=
  integral_nonneg fun _ => Probe.Law.nonneg _ _

theorem letter_total (P : ER.Law) : ∑ i, letterProb hk P i = 1 := by
  unfold letterProb
  rw [← integral_finsetSum _ (fun i _ => letter_int hk P i)]
  simp [Probe.Law.total]

theorem rate_bounds (P : ER.Law) (i : Option (Fin k)) (x : UnitInterval) :
    letterProb hk P i ≤ rate hk P i x ∧ rate hk P i x ≤ 2 * letterProb hk P i := by
  refine ⟨integral_mono (letter_int hk P i) (tilted_integrable hk _ _ _) (theta_le_tilted hk i x),?_⟩
  rw [letterProb,← integral_const_mul]
  refine integral_mono (tilted_integrable hk _ _ _) ((letter_int hk P i).const_mul _) ?_
  intro y
  dsimp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Reverse.bound hk x.property y.property).2
    ((theta hk y).nonneg i)

def halfMass (a : Half H.J k) := H.ν.w a.1 * letterProb hk (H.U a.1) a.2

theorem half_nn (a : Half H.J k) : 0 ≤ halfMass hk H a :=
  mul_nonneg (H.ν.nonneg _) (letter_nn hk _ _)

theorem half_total : ∑ a, halfMass hk H a = 1 := by
  simp only [Half,halfMass,Fintype.sum_prod_type,← mul_sum,letter_total,mul_one,H.ν.total]

theorem edge_bounds (hs : Stationary hk H.ν H.U hd H.build) (a : Tag H.J k)
    (ok : compatible a.1.2 a.2.2 = 1) :
    halfMass hk H a.1 * halfMass hk H a.2 ≤ supply hd (baseStars hk H) a ∧
    supply hd (baseStars hk H) a ≤ 2 * (halfMass hk H a.1 * halfMass hk H a.2) := by
  let Q := H.U a.2.1
  let g (s : UnitInterval) := (theta hk s).w a.1.2 * letterProb hk Q a.2.2
  let f := shoulder hk Q a.1.2 a.2.2
  have cmp (s) : g s ≤ f s ∧ f s ≤ 2 * g s := by
    have e : f s = (theta hk s).w a.1.2 * rate hk Q a.2.2 s := by
      unfold f shoulder rate
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp [omega,ok,tilted,Reverse.inv,div_eq_mul_inv,mul_assoc])
    rw [e]
    have hn := (theta hk s).nonneg a.1.2
    obtain ⟨lo,hi⟩ := rate_bounds hk Q a.2.2 s
    exact ⟨mul_le_mul_of_nonneg_left lo hn,(mul_le_mul_of_nonneg_left hi hn).trans_eq
      (by unfold g; ring)⟩
  have ig : Integrable g (H.U a.1.1).toMeasure := (letter_int hk _ _).mul_const _
  have ii : Integrable f (H.U a.1.1).toMeasure :=
    (shoulder_cont hk _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono ig ii fun s => (cmp s).1
  have hi := integral_mono ii (ig.const_mul 2) fun s => (cmp s).2
  have hn := mul_nonneg (H.ν.nonneg a.1.1) (H.ν.nonneg a.2.1)
  have eq : (∫ s, g s ∂(H.U a.1.1).toMeasure) =
      letterProb hk (H.U a.1.1) a.1.2 * letterProb hk Q a.2.2 := integral_mul_const _ _
  rw [eq] at lo
  rw [integral_const_mul,eq] at hi
  rw [supply_eq hk H.ν H.U hd H.build hs]
  change _ ≤ H.ν.w a.2.1 * (H.ν.w a.1.1 * ∫ s, f s ∂(H.U a.1.1).toMeasure) ∧
    H.ν.w a.2.1 * (H.ν.w a.1.1 * ∫ s, f s ∂(H.U a.1.1).toMeasure) ≤ _
  unfold halfMass
  unfold Q at *
  constructor <;> linarith only [mul_le_mul_of_nonneg_left lo hn,mul_le_mul_of_nonneg_left hi hn]

#print axioms edge_bounds
end Response.ERLower.WordKernel
