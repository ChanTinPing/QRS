module

public import TrueFourCycleLongInjectiveActualCellAssemble
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- Uniform geometric modulus over the triangular retained-length
cell; no extra factor for the number of lengths. The signed phase
cube pays them through its normalization rather than by counting. -/
theorem longInjective_actual_uniform_cell_bill_coarse
    (J k a b : ℕ) (hJ : k+1+a+b≤J) (h X δ ξ : ℝ)
    (hh : 0<h) (hX : 1≤X) (hδ : 0≤δ) (hξ : 0≤ξ) (hInv : 1/h≤δ)
    (hSmall : ((J:ℝ)+3)^2*δ≤1/10) (hSharp : ξ≤1) :
    let u := (k+1:ℝ)*(δ+(k+3:ℝ)/h)
    let w := ξ+4*((a+b:ℝ)^2+(a+b:ℝ)*(k+3:ℝ))/h
    let ε := 2*u+w*(1+2*u)
    let η := 20000*(J:ℝ)*X^3*δ
    let M := 4*η+2*ξ+10*((J:ℝ)+3)^2*δ
    0≤ε ∧ u≤1/2 ∧ η*(1+ε)+ε≤M := by
  intro u w ε η M
  have hJR : (k:ℝ)+1+a+b≤J := by exact_mod_cast hJ
  have hJR0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hδ1 : 0≤1/h := by positivity
  have hU : u≤((J:ℝ)+3)^2*δ := by
    calc
      _ = (k+1:ℝ)*(δ+(k+3:ℝ)*(1/h)) := by unfold u; ring
      _ ≤ (k+1:ℝ)*(δ+(k+3:ℝ)*δ) := by gcongr
      _ = (((k:ℝ)+1)*((k:ℝ)+4))*δ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        rw [pow_two]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hW : w≤ξ+4*((J:ℝ)+3)^2*δ := by
    have H : ((a+b:ℝ)) * ((a+b:ℝ)+(k+3:ℝ))≤((J:ℝ)+3)^2 := by
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc
      _ = ξ+4*((a+b:ℝ)*(a+b+(k+3:ℝ)))*(1/h) := by unfold w; ring
      _ ≤ ξ+4*((J:ℝ)+3)^2*δ := by gcongr
  have hU1 : u≤1/2 := hU.trans (hSmall.trans (by norm_num))
  have hW0 : 0≤w := by unfold w; positivity
  have hε0 : 0≤ε := by unfold ε u; positivity
  have hE : ε≤2*ξ+10*((J:ℝ)+3)^2*δ := by
    have H := mul_le_mul_of_nonneg_left (show 1+2*u≤2 by linarith) hW0
    unfold ε
    nlinarith only [H,hU,hW]
  have hη0 : 0≤η := by unfold η; positivity
  have H := mul_le_mul_of_nonneg_left (show 1+ε≤4 by linarith only [hE,hSharp,hSmall]) hη0
  refine ⟨hε0,hU1,?_⟩
  unfold M
  linarith only [hE,H]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
