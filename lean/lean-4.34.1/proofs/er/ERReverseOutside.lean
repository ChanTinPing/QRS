module

public import ERReverseFree
@[expose] public section

/-! The other children are independent of the selected child.
Integrating the two missed colours against their cavity law costs
the same two-colour exterior as in the marked-path estimate. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def inputValue (f : Half H.J k → ℝ) (z : H.J) (x : UnitInterval) :=
  avg (theta hk x) (fun a => f (z,a))

theorem inputValue_cont (f : Half H.J k → ℝ) (z : H.J) : Continuous (inputValue hk H f z) := by
  unfold inputValue avg
  exact continuous_finsetSum _ fun i _ => (theta_cont hk i).mul continuous_const

theorem inputValue_eq (f : Half H.J k → ℝ) :
    (∑ z, H.ν.w z * ∫ x, inputValue hk H f z x ∂(H.U z).toMeasure) =
      ∑ a, halfMass hk H a * f a := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  unfold inputValue avg
  rw [integral_finsetSum _ (fun i _ => (letter_int hk (H.U z) i).mul_const _),mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_mul_const,halfMass,mul_assoc]; rfl

theorem inputValue_price {P : ER.Law} (mix : Mixture H.ν H.U P) (i : Fin (n+1))
    (f : Half H.J k → ℝ) :
    raw H.ν H.U (fun h u => inputValue hk H f (h i) (u i) * exteriorFee k (tail i u)) =
      (∑ a, halfMass hk H a * f a) * outsideCost k P n := by
  let G (z : H.J) (u : Inputs n) (x : UnitInterval) := inputValue hk H f z x * exteriorFee k u
  let T (z : H.J) (h : Fin (n+1) → H.J) (u : Inputs (n+1)) :=
    if h i = z then G z (tail i u) (u i) else 0
  have ct (z h) : Continuous (T z h) := by
    unfold T
    split
    · exact ((inputValue_cont hk H f z).comp (continuous_apply i)).mul
        ((fee_cont hk).comp (tail_cont i))
    exact continuous_const
  have pick (z) : raw H.ν H.U (T z) =
      H.ν.w z * ((∫ t, inputValue hk H f z t ∂(H.U z).toMeasure) * outsideCost k P n) := by
    have cg : Continuous (fun x : Inputs n × UnitInterval => G z x.1 x.2) :=
      ((inputValue_cont hk H f z).comp continuous_snd).mul ((fee_cont hk).comp continuous_fst)
    refine (raw_pick H.ν H.U i z (fun _ => G z) (fun _ => cg)).trans ?_
    simp only [G,integral_mul_const,raw_scale,raw_project H.ν H.U mix _ (fee_cont hk)]
    rfl
  rw [← inputValue_eq hk H f,sum_mul]
  refine Eq.trans ?_ (sum_congr rfl fun z _ => (pick z).trans (mul_assoc _ _ _).symm)
  rw [← raw_sum H.ν H.U univ T ct]
  simp [T,G]

#print axioms inputValue_price
end Response.ERLower.WordKernel
