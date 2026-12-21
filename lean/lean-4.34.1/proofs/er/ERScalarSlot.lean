module

public import ERPriceBase
public import ERHistoryStrict
@[expose] public section

/-! The unconditioned observation of a single input scalar and
its conditional expected log density. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

def slot (i : H.J) (s : UnitInterval) : C(Posterior (Letters hd hk H),ℝ) :=
  ⟨fun q => avg (theta hk s) (fun x => K.read (t (i,x)) q),
    continuous_finsetSum _ fun _ _ => continuous_const.mul (K.read _).continuous⟩

theorem slot_cont (i : H.J) :
    Continuous (fun z : UnitInterval × Posterior (Letters hd hk H) =>
      slot hd hk H t K i z.1 z.2) := by
  simp only [slot,ContinuousMap.coe_mk,avg]
  exact continuous_finsetSum _ fun x _ =>
    ((theta_cont hk x).comp continuous_fst).mul ((K.read (t (i,x))).continuous.comp continuous_snd)

include strict in
theorem slot_pos (i : H.J) (s : UnitInterval) (q) : 0 < slot hd hk H t K i s q := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < (theta hk s).w x := by
    by_contra! h
    have eq := (theta hk s).total
    linarith [sum_nonpos (s:=univ) (fun y _ => h y)]
  exact lt_of_lt_of_le (mul_pos hx (strict (t (i,x)) q))
    (single_le_sum (f:=fun a => (theta hk s).w a * K.read (t (i,a)) q)
      (fun _ _ => mul_nonneg (Probe.Law.nonneg _ _) (K.nonneg _ _)) (mem_univ x))

theorem slot_mass (i : H.J) (s : UnitInterval) :
    (∫ q, slot hd hk H t K i s q ∂Γ.val) = 1 := by
  simp only [slot,ContinuousMap.coe_mk,avg]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,K.scale,mul_one,Probe.Law.total]
  exact fun x _ => ((K.read (t (i,x))).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _

def slotCost (i : H.J) (x : Option (Fin k)) (s : UnitInterval) :=
  K.fee (t (i,x)) (slot hd hk H t K i s)

include strict in
theorem slot_cost_cont (i : H.J) (x : Option (Fin k)) :
    Continuous (slotCost hd hk H t K i x) := by
  let f (s : UnitInterval) (q) := K.read (t (i,x)) q * Real.log (slot hd hk H t K i s q)
  have c : Continuous (Function.uncurry f) :=
    ((K.read _).continuous.comp continuous_snd).mul
      ((slot_cont hd hk H t K i).log (fun z => (slot_pos hd hk H t K strict i z.1 z.2).ne'))
  unfold slotCost Reader.fee
  simpa [f] using continuous_parametric_integral_of_continuous (μ:=Γ.val) (f:=f) c isCompact_univ

#print axioms slot_cost_cont
end Response.ERLower.WordKernel
