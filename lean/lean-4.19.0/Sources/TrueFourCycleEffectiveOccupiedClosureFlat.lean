module

public import TrueFourCycleEffectivePhysicalAnchorPackage
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem effective_product_flat_entry_col (A B : Matrix I I ℝ) {d P : ℝ}
    (hd : 0≤d) (hA : ∀ i j,|A i j|≤d) (hB : ∀ j,columnAbs B j≤P) (i j : I) :
    |(A*B) i j|≤d*P := by
  calc
    _ ≤ ∑ z,|A i z| * |B z j| := effective_matrix_mul_abs_le_sum A B i j
    _ ≤ ∑ z,d * |B z j| := sum_le_sum (fun z _=>mul_le_mul_of_nonneg_right (hA i z) (abs_nonneg _))
    _ = d*columnAbs B j := by unfold columnAbs; rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB j) hd

theorem effective_product_flat_entry_row (A B : Matrix I I ℝ) {d P : ℝ}
    (hd : 0≤d) (hA : ∀ i j,|A i j|≤d) (hB : ∀ i,rowAbs B i≤P) (i j : I) :
    |(B*A) i j|≤d*P := by
  have h := effective_product_flat_entry_col Aᵀ Bᵀ hd (fun i j=>hA j i) hB j i
  rwa [←Matrix.transpose_mul] at h

theorem effective_occupied_closure_after_flat (M A B : Matrix I I ℝ) {d P : ℝ}
    (hd : 0≤d) (hM : ∀ i j,0≤M i j)
    (hA : ∀ i j,|A i j|≤d) (hB : ∀ j,columnAbs B j≤P) :
    (∑ i,∑ j,M i j * |(A*B) i j|) ≤ (∑ i,∑ j,M i j)*(d*P) := by
  simp_rw [Finset.sum_mul]
  exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>
    mul_le_mul_of_nonneg_left (effective_product_flat_entry_col A B hd hA hB i j) (hM i j)))

/-- The closing condition chooses actual occupied link edges. The
signed suffix is already grouped into (B) before absolute values;
the early (1/|N_v|) entry gain survives the closing restriction. -/
theorem effective_actual_occupied_closure_after_flat {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os,Eligible g a)
    (hPool : ∀ a,Eligible g a→a∈os) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBounds : ∀ e∈g.toFinset,e.2<N) (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g)
    (A B : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    {c P : ℝ} (hc : 0≤c) (hP : 0≤P)
    (hA : ∀ i j,|A i j|≤c*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹)
    (hB : ∀ j,columnAbs B j≤P) :
    (∑ i,∑ j,(D*effectivePhysicalLink g u D i j) * |(A*B) i j|) ≤ (Δ:ℝ)*c*P := by
  letI := effective_physical_spoke_nonempty g u
  let k : ℝ := Fintype.card (effectivePhysicalSpoke g u)
  have hk : 0<k := by unfold k; exact_mod_cast Fintype.card_pos
  let M := fun i j=>D*effectivePhysicalLink g u D i j
  have hM (i j) : 0≤M i j := mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le i j)
  have hFlat : 0≤c*k⁻¹ := by positivity
  have h₁ := effective_occupied_closure_after_flat M A B hFlat hM hA hB
  have hRows := (effective_physical_link_rows g os hw hPool hSort hBounds hΔ D hD.le u).1
  have hMrow (i) : ∑ j,M i j≤(Δ:ℝ) := by
    unfold M
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hRows i) hD.le).trans_eq
      (by rw [←mul_assoc,mul_comm D (Δ:ℝ),mul_assoc,mul_inv_cancel₀ hD.ne',mul_one])
  have h₂ : ∑ i,∑ j,M i j≤k*(Δ:ℝ) := by simpa [k] using sum_le_sum (s:=univ) (fun i _=>hMrow i)
  refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (mul_nonneg hFlat hP)).trans_eq ?_)
  calc
    _ = (k*k⁻¹)*((Δ:ℝ)*c*P) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hk.ne',one_mul]

#print axioms effective_actual_occupied_closure_after_flat
end
end JSP960.TrueFourCycle
