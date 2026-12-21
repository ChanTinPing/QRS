module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterWeightBound
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterBarrier
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical
noncomputable section
variable {E T : Type} [DecidableEq T]

private theorem abs_integral_le_barrier (f : ℝ→ℝ) (t b c : ℝ)
    (ht : 0≤t) (hc : 0≤c) (hF : Continuous f)
    (h : ∀ u∈Icc 0 t,|f u|≤b*(c*Real.exp (b*u))) :
    |∫ u in (0:ℝ)..t,f u|≤ c*Real.exp (b*t) := by
  have hB : Continuous (fun u=>b*(c*Real.exp (b*u))) := by fun_prop
  have hI : |∫ u in (0:ℝ)..t,f u|≤∫ u in (0:ℝ)..t,|f u| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f) ht)
  exact hI.trans ((intervalIntegral.integral_mono_on ht (hF.abs.intervalIntegrable _ _)
    (hB.intervalIntegrable _ _) h).trans (degree_gate_jet_exponential_barrier t c b ht hc))

theorem degree_gate_parameter_depth_bounds (C : Catalog (E:=E) (T:=T)) (τ : T)
    (B : ℝ) (hB₀ : 0≤B) (hB : ∀ e,((C.offers e).card:ℝ)≤B)
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (n : ℕ) :
    ∀ e q t,t∈Icc (0:ℝ) 1 →
      let D := C.degreeGateParameterDepth τ n e q t
      let L := 2+2*B
      |D.d a|≤Real.exp (L*t) ∧
      |D.dd a|≤L*Real.exp (2*L*t) ∧
      |D.ddd a|≤(2*L^2)*Real.exp (3*L*t) := by
  induction n with
  | zero =>
    intro e q t ht D L
    have hL : 0≤L := by dsimp [L]; positivity
    change |(0:ℝ)|≤_ ∧ |(0:ℝ)|≤_ ∧ |(0:ℝ)|≤_
    rw [abs_zero]
    exact ⟨(Real.exp_pos _).le,by positivity,by positivity⟩
  | succ n ih =>
    intro e q t ht D L
    have hL : 0≤L := by dsimp [L]; positivity
    let F := fun u=>C.degreeGateParameterWeighted τ (fun e q=>C.degreeGateParameterDepth τ n e q u) e q
    have hF := degree_gate_weighted_jet_joint C τ _ e q (degree_gate_parameter_depth_joint C τ n)
    have hSnd : Continuous (fun u : ℝ=>(a,u)) := continuous_const.prodMk continuous_id
    have hFs : Continuous (fun u=>(F u).d a) ∧ Continuous (fun u=>(F u).dd a) ∧ Continuous (fun u=>(F u).ddd a) :=
      ⟨hF.2.1.comp hSnd,hF.2.2.1.comp hSnd,hF.2.2.2.comp hSnd⟩
    have hReg (u : ℝ) (hu : u∈Icc 0 t) :
        |(F u).d a|≤L*Real.exp (L*u) ∧
        |(F u).dd a|≤(2*L)*(L*Real.exp ((2*L)*u)) ∧
        |(F u).ddd a|≤(3*L)*((2*L^2)*Real.exp ((3*L)*u)) := by
      have hU : u∈Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
      let P := Real.exp (L*u)
      let Q := L*Real.exp (2*L*u)
      let R := (2*L^2)*Real.exp (3*L*u)
      have hP : 1≤P := Real.one_le_exp (mul_nonneg hL hu.1)
      have hQ : 0≤Q := by dsimp [Q]; positivity
      have hR : 0≤R := by dsimp [R]; positivity
      have hh := degree_gate_parameter_weighted_bounds C τ (fun e q=>C.degreeGateParameterDepth τ n e q u)
        e q a P Q R B ha hP hQ hR hB ?_
      · exact ⟨hh.2.1,hh.2.2.1.trans_eq (degree_gate_jet_barrier_second L u),
          hh.2.2.2.trans_eq (degree_gate_jet_barrier_third L u)⟩
      · intro g o
        have hX := degree_gate_parameter_depth_value C τ n a ha g o u hU
        have hA : ENNReal.ofReal a≤1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
        letI : Fact (ENNReal.ofReal a≤1) := ⟨hA⟩
        have hBds := degree_gate_depth_bounds C τ (ENNReal.ofReal a) n g o u hU
        exact ⟨⟨hBds.1.trans hX.ge, hX.le.trans (hBds.2.trans hU.2)⟩,ih g o u hU⟩
    refine ⟨?_,?_,?_⟩
    · simpa using abs_integral_le_barrier (fun u=>(F u).d a) t L 1 ht.1 zero_le_one hFs.1
        (fun u hu=>by simpa using (hReg u hu).1)
    · exact abs_integral_le_barrier (fun u=>(F u).dd a) t (2*L) L ht.1 hL hFs.2.1
        (fun u hu=>(hReg u hu).2.1)
    · exact abs_integral_le_barrier (fun u=>(F u).ddd a) t (3*L) (2*L^2) ht.1 (by positivity) hFs.2.2
        (fun u hu=>(hReg u hu).2.2)

end
end JSP960.BookPrivateCavity
