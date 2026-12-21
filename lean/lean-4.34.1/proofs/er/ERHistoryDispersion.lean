module

public import ERHistoryLimit
@[expose] public section

/-! Conditional mean absolute deviation. Replacing a child by its
conditional mean preserves the one-colour absence factor exactly. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ}

def deviation (P : ER.Law) := ∫ t, |t.val - wild P| ∂P.toMeasure

def spread (H : History l) := avg H.ν (fun i => deviation (H.U i))

def centre (P : ER.Law) : UnitInterval := ⟨wild P,scalar_bounds _⟩

def crushed (P : ER.Law) : ER.Law := ⟨Measure.dirac (centre P), by infer_instance⟩

theorem crushed_mean (P : ER.Law) : wild (crushed P) = wild P := by
  simp [crushed,wild,centre]

theorem deviation_range (P : ER.Law) : 0 ≤ deviation P ∧ deviation P ≤ 1 := by
  have ci : Continuous (fun t : UnitInterval => |t.val-wild P|) := by fun_prop
  have ii : Integrable (fun t : UnitInterval => |t.val-wild P|) P.toMeasure :=
    ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd (t : UnitInterval) : |t.val-wild P| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(scalar_bounds P).1,(scalar_bounds P).2,t.property.1,t.property.2]
  exact ⟨integral_nonneg (fun _ => abs_nonneg _),by
    simpa [deviation] using integral_mono ii (integrable_const 1) bd⟩

theorem spread_range (H : History l) : 0 ≤ spread H ∧ spread H ≤ 1 :=
  ⟨Probe.nonneg _ fun _ => (deviation_range _).1,
    (Probe.mono H.ν (g:=fun _ => 1) (fun i => (deviation_range (H.U i)).2)).trans_eq
      (avg_const _ _)⟩

theorem deviation_le (P : ER.Law) (a : ℝ) :
    deviation P ≤ 2 * ∫ t, |t.val-a| ∂P.toMeasure := by
  have ii (b) : Integrable (fun t : UnitInterval => t.val-b) P.toMeasure :=
    (show Continuous (fun t : UnitInterval => t.val-b) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have av : |wild P - a| ≤ ∫ t, |t.val-a| ∂P.toMeasure := by
    have int : Integrable (fun t : UnitInterval => t.val) P.toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := abs_integral_le_integral_abs (μ:=P.toMeasure) (f:=fun t : UnitInterval => t.val-a)
    rw [integral_sub int (integrable_const a)] at h
    simpa [wild] using h
  have bd (t : UnitInterval) : |t.val-wild P| ≤ |t.val-a| + |wild P-a| := by
    simpa [abs_sub_comm a (wild P)] using abs_sub_le t.val a (wild P)
  refine (integral_mono (ii (wild P)).abs ((ii a).abs.add (integrable_const _)) bd).trans ?_
  simp only [Pi.add_apply,integral_add (ii a).abs (integrable_const _),two_mul,
    integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl av

theorem crush_gap (P : ER.Law) : Gap P (crushed P) (deviation P) := by
  intro f L _ cf hl
  have ci : Continuous (fun t : UnitInterval => |t.val - wild P|) := by fun_prop
  have ii := ci.integrable_of_hasCompactSupport (μ:=P.toMeasure) (HasCompactSupport.of_compactSpace _)
  have int : Integrable f P.toMeasure :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have avg_eq : (∫ t, f t ∂(crushed P).toMeasure) =
      ∫ _ : UnitInterval, f (centre P) ∂P.toMeasure := by simp [crushed]
  rw [avg_eq,← integral_sub int (integrable_const _),deviation,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (int.sub (integrable_const _)).abs (ii.const_mul L) (fun t => hl t (centre P)))

theorem background_charge (hk : 3 ≤ k) (R : ArrayLaw n) (P : ER.Law)
    {f : UnitInterval → ℝ} (cf : Continuous f) (hl : LipTest f 1) :
    |(∫ u, partialTest (by omega : 2 ≤ k) f P u ∂ER.joint R) -
     ∫ u, partialTest (by omega : 2 ≤ k) f (crushed P) u ∂ER.joint R| ≤
      variationFactor k 1 (deviation P) * ∏ i, missOne k (R i) := by
  have hk' : 2 ≤ k := by omega
  have hi (T : ER.Law) : Integrable (fun u => partialTest hk' f T u) (ER.joint R) :=
    (partial_cont hk' cf n T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Continuous (fun u : Inputs n =>
      variationFactor k 1 (deviation P) * avoiding k 1 (inputs u)) := by
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin n → UnitInterval) =>
        1 - ((1 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin n)) ?_
    intro i _
    fun_prop
  rw [← integral_sub (hi P) (hi (crushed P))]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hi P).sub (hi (crushed P))).abs
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => one_input hk cf zero_le_one hl (crush_gap P) u)).trans_eq ?_)
  rw [integral_const_mul,background_product]

#print axioms background_charge
end Response.ERLower.WordKernel
