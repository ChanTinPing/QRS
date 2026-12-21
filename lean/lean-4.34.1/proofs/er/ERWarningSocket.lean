module

public import ERWarningMix
@[expose] public section

/-! Marginal at any ordered socket before and after averaging the
excess degree. A single stationarity identity is used for the latter. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ} {d : ℝ} {J : Type} (hk : 2 ≤ k)

theorem omega_cont (x y : Option (Fin k)) :
    Continuous (fun z : UnitInterval × UnitInterval => omega hk z.1 z.2 x y) := by
  have hq : Continuous (fun z : UnitInterval × UnitInterval => ER.q k z.1 z.2) := by
    unfold ER.q
    fun_prop
  exact Continuous.div (((theta_cont hk x).comp continuous_fst).mul
    ((theta_cont hk y).comp continuous_snd) |>.mul continuous_const)
    hq (fun z => (q_pos hk z.1 z.2).ne')

def shoulder (P : ER.Law) (x y : Option (Fin k)) (s : UnitInterval) :=
  ∫ t, omega hk s t x y ∂P.toMeasure

theorem shoulder_cont (P : ER.Law) (x y : Option (Fin k)) : Continuous (shoulder hk P x y) := by
  unfold shoulder
  simpa using continuous_parametric_integral_of_continuous
    (μ := P.toMeasure) (f := fun s t : UnitInterval => omega hk s t x y)
    (omega_cont hk x y) isCompact_univ

variable [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)

def socketMass (B : (Fin n → J) → J) (a : Tag J k) :=
  ν.w a.2.1 * raw ν U (fun h u => if B h = a.1.1 then
    shoulder hk (U a.2.1) a.1.2 a.2.2 (message hk u) else 0)

theorem sample_port (B : (Fin n → J) → J) (a : Tag J k) (b : Fin (n+1)) :
    avg (sample hk ν U B) (fun w => if (w b).tag = a then 1 else 0) = socketMass hk ν U B a := by
  let F (h : Fin n → J) (u : Inputs n) (t : UnitInterval) :=
    if B h = a.1.1 then omega hk (message hk u) t a.1.2 a.2.2 else 0
  have cf (h) : Continuous (fun z : Inputs n × UnitInterval => F h z.1 z.2) := by
    by_cases he : B h = a.1.1
    · have hcont : Continuous (fun z : Inputs n × UnitInterval => (message hk z.1,z.2)) :=
        ((continuous_message hk n).comp continuous_fst).prodMk continuous_snd
      simp only [F,he,↓reduceIte]
      have step (f : UnitInterval × UnitInterval → ℝ) (cf : Continuous f) :
          Continuous (fun z : Inputs n × UnitInterval => f (message hk z.1,z.2)) :=
        cf.comp hcont
      exact step _ (omega_cont hk a.1.2 a.2.2)
    simp only [F,he,↓reduceIte]
    exact continuous_const
  rw [sample_avg,socketMass]
  simp only [marked_port]
  refine Eq.trans ?_ ((raw_pick ν U b a.2.1 F cf).trans ?_)
  · apply congrArg (raw ν U)
    funext h u
    by_cases he : h b = a.2.1 <;> simp [portMass,buildOut,F,he]
  congr 1
  apply congrArg (raw ν U)
  funext h u
  by_cases he : B h = a.1.1 <;> simp [shoulder,F,he]

omit [Fintype J] in
theorem socket_read {X : Type} [Fintype X] (π : Probe.Law X) (f : X → Fin (n+1) → ℝ) :
    avg π (fun w => (∑ b, f w b)/((n:ℝ)+1)) =
      (∑ b, avg π (fun w => f w b))/((n:ℝ)+1) := by
  simp only [div_eq_mul_inv,scale_right,avg_finset_sum']

omit [Fintype J] in
theorem socket_const {X : Type} [Fintype X] (π : Probe.Law X)
    (f : X → Fin (n+1) → ℝ) (r : ℝ) (h : ∀ b, avg π (fun w => f w b) = r) :
    avg π (fun w => (∑ b, f w b)/((n:ℝ)+1)) = r := by
  rw [socket_read]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]

variable (hd : 0 < d) (B : Builder J l)

def Stationary := ∀ i (f : UnitInterval → ℝ), Continuous f →
  avg (Macro.tag hd l) (fun j => raw ν U (fun h u =>
    if B j h = i then f (message hk u) else 0)) = ν.w i * ∫ s, f s ∂(U i).toMeasure

def edgeMass (a : Tag J k) :=
  ν.w a.2.1 * (ν.w a.1.1 * ∫ s, shoulder hk (U a.2.1) a.1.2 a.2.2 s ∂(U a.1.1).toMeasure)

theorem supply_eq (hs : Stationary hk ν U hd B) (a : Tag J k) :
    Macro.supply hd (stars hk ν U B) a = edgeMass hk ν U a := by
  calc
    _ = avg (Macro.tag hd l) (fun j => socketMass hk ν U (B j) a) := by
      apply congrArg (avg (Macro.tag hd l))
      funext j
      refine Eq.trans ?_ (socket_const (sample hk ν U (B j))
        (fun w b => if (w b).tag = a then 1 else 0) _ (sample_port hk ν U (B j) a))
      apply congrArg (avg (sample hk ν U (B j)))
      funext w
      congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases h : (w b).tag = a <;> simp [h]
    _ = _ := by
      unfold socketMass edgeMass
      rw [Probe.scale,hs _ _ (shoulder_cont hk _ _ _)]

#print axioms supply_eq
end Response.ERLower.WordKernel
