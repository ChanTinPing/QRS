module

public import TrueFourCycleNativeLateLongScalarCanonical
@[expose] public section

/-! Match the literal long-sheet prefix price to the canonical
three-length scalar at the actual integer cut. A link of L=a+1
has 2a+4 declared edges and at most n^a choices of internal
labels for fixed outer labels. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section

def actualLongExteriorLengthPrice (N p D κ : ℝ) (a b s : ℕ) : ℝ :=
  let np := a+1+b+s-557
  let α := paidWindowMass κ 1
  let seed : ℝ := 2*(a:ℝ)+4
  ((N:ℝ)*(27^3*N)^b*(27^20*(2*(seed+(b:ℝ)+2))^43))*
    (p^(7+2*(a+b))*((4*(6:ℝ)^20*(42*seed)*23^(a+1))*((3*D)^s*
      (Real.exp 464*(464:ℝ)^(a+1+b+s)*(α^np/(np.factorial:ℝ))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 23000000 in
theorem eventually_anchored_long_actual_exterior_length_sum :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
    ∀ A B S : ℕ,∀ row : ℝ,0≤row → row≤3*lowerCommonD n → 1024≤lowerCommonD n →
    2*(∑ a∈Finset.range A,∑ b∈Finset.range B,∑ s∈Finset.range S,
      (n:ℝ)^a*actualLongExteriorLengthPrice (n:ℝ) p row (lowerCommonD n) a b s)≤(n:ℝ)^(-9/4:ℝ) := by
  let C : ℝ := 2*27^20*4^43*(4*(6:ℝ)^20*84)*(23*464)*Real.exp 464
  have hC : 0≤C := by
    unfold C
    apply mul_nonneg
    · norm_num
    · exact Real.exp_nonneg _
  filter_upwards [eventually_canonical_late_long_sector_scalar C 4 hC (by norm_num) 44 557
    (by norm_num) (by norm_num)] with n hCan
  intro p hp hDen A B S row hRow hRow' hD
  let D := lowerCommonD n
  let α := paidWindowMass D 1
  let paid (a b s : ℕ) := a+b+s-557
  have hα : 0≤α := (paid_window_small_on_unit hD (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
  have hα₁ : α≤1 := (paid_window_small_on_unit hD (by norm_num : (1:ℝ)∈Set.Icc 0 1)).2.trans (by norm_num)
  let X (a b s : ℕ) := (4+(a:ℝ)+(b:ℝ)+(s:ℝ))^44*(23:ℝ)^a*(27^3:ℝ)^b*(464:ℝ)^(a+b+s)*
      (n:ℝ)^(a+b+1)*p^(7+2*(a+b))*(3*row)^s*(α^(paid a b s)/((paid a b s).factorial:ℝ))
  have hOne (a b s : ℕ) : 2*((n:ℝ)^a*actualLongExteriorLengthPrice (n:ℝ) p row D a b s)≤C*X a b s := by
    let x := (4+(a:ℝ)+(b:ℝ)+(s:ℝ))
    have hx : 0≤x := by unfold x; positivity
    have hY : (2*(2*(a:ℝ)+4+(b:ℝ)+2))≤4*x := by
      unfold x
      linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) s]
    have hZ : (42*(2*(a:ℝ)+4))≤84*x := by
      unfold x
      linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) s]
    let y := 2*(2*(a:ℝ)+4+(b:ℝ)+2)
    let z := 42*(2*(a:ℝ)+4)
    have hYZ : y^43*z≤4^43*84*x^44 := by
      have h := mul_le_mul (pow_le_pow_left₀ (show 0≤y by unfold y; positivity) hY 43) hZ
        (show 0≤z by unfold z; positivity) (by positivity : 0≤(4*x)^43)
      refine h.trans_eq ?_
      rw [mul_pow (4:ℝ) x 43,show (44:ℕ)=43+1 by decide,pow_succ x 43]
      ac_rfl
    let P := (23:ℝ)^a*(27^3:ℝ)^b*(464:ℝ)^(a+b+s)*
      (n:ℝ)^(a+b+1)*p^(7+2*(a+b))*(3*row)^s
    let C₀ : ℝ := 2*27^20*4*(6:ℝ)^20*(23*464)*Real.exp 464
    have h' : α^(a+1+b+s-557)/((a+1+b+s-557).factorial:ℝ)≤
        α^(paid a b s)/((paid a b s).factorial:ℝ) := by
      have hShift : a+1+b+s-557=paid a b s ∨ a+1+b+s-557=paid a b s+1 := by
        unfold paid
        omega
      rcases hShift with h|h
      · rw [h]
      · rw [h,pow_succ,Nat.factorial_succ,Nat.cast_mul]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hA : α≤((paid a b s+1:ℕ):ℝ) :=
          hα₁.trans (by exact_mod_cast (show 1≤paid a b s+1 by omega))
        calc
          _ ≤ α^(paid a b s)*((paid a b s+1:ℕ):ℝ)*((paid a b s).factorial:ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity)
          _ = _ := by ring
    calc
      _ = C₀*(y^43*z)*P*(α^(a+1+b+s-557)/((a+1+b+s-557).factorial:ℝ)) := by
        unfold C₀ y z P actualLongExteriorLengthPrice α
        dsimp only
        rw [show a+1+b+s=a+b+s+1 by omega,pow_succ (464:ℝ),pow_succ (23:ℝ)]
        rw [mul_pow (27^3:ℝ) (n:ℝ)]
        rw [pow_succ (n:ℝ),pow_add (n:ℝ) a b]
        simp only [div_eq_mul_inv]
        generalize hz : (2*(2*(a:ℝ)+4+(b:ℝ)+2))^43 = z'
        ring
      _ ≤ C₀*(4^43*84*x^44)*P*(α^(paid a b s)/((paid a b s).factorial:ℝ)) := by
        have hP : 0≤P := by unfold P; positivity
        have hC₀ : 0≤C₀ := by unfold C₀; positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYZ hC₀) hP
        exact mul_le_mul hm h' (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
          (by positivity)
      _ = _ := by unfold C₀ C P X x; simp only [div_eq_mul_inv]; ac_rfl
  have hSum := Finset.sum_le_sum (s:=Finset.range A) (fun a _=>Finset.sum_le_sum (s:=Finset.range B)
    (fun b _=>Finset.sum_le_sum (s:=Finset.range S) (fun s _=>hOne a b s)))
  have hBoth : 2*(∑ a∈Finset.range A,∑ b∈Finset.range B,∑ s∈Finset.range S,
      (n:ℝ)^a*actualLongExteriorLengthPrice (n:ℝ) p row D a b s) ≤
      C*(∑ a∈Finset.range A,∑ b∈Finset.range B,∑ s∈Finset.range S,X a b s) := by
    simp only [Finset.mul_sum]
    exact hSum
  exact hBoth.trans (hCan p hp hDen A B S row hRow hRow' hD paid (fun a b s=>by
    unfold paid
    omega))

end
end JSP960.TrueFourCycle

