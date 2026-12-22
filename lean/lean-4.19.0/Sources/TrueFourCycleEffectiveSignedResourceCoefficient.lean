module

public import TrueFourCycleEffectiveSignedNativeNonautonomous
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPrefixSemigroup
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

/-- The differentiated physical gate multiplies each of its two sibling
coordinates by this coefficient, in the normalised phase clock. -/
def effectiveResourceGateWeight (q m x y z : ℝ) : ℝ := x*y*z/(q^2*m)

theorem effective_resource_gate_weight_close {q m x y z δ : ℝ} (hq : 0<q)
    (hδ : 0≤δ) (hδ₁ : δ≤1/2)
    (hm : |m/q-1|≤δ) (hx : |x/q-1|≤δ) (hy : |y/q-1|≤δ) (hz : |z/q-1|≤δ) :
    |effectiveResourceGateWeight q m x y z-1|≤16*δ := by
  let a:=x/q
  let b:=y/q
  let c:=z/q
  let d:=m/q
  have hd : 1/2≤d := by linarith only [(abs_le.mp hm).1,hδ₁]
  have hd₀ : 0<d := by linarith
  have hb₀ : 0≤b := by linarith only [(abs_le.mp hy).1,hδ₁]
  have hc₀ : 0≤c := by linarith only [(abs_le.mp hz).1,hδ₁]
  have hb₁ : b≤3/2 := by linarith only [(abs_le.mp hy).2,hδ₁]
  have hc₁ : c≤3/2 := by linarith only [(abs_le.mp hz).2,hδ₁]
  have hnum : |a*b*c-d|≤8*δ := by
    rw [show a*b*c-d=(a-1)*b*c+((b-1)*c+(c-1))+(1-d) by ring]
    have h1 : |(a-1)*b*c|≤δ*(3/2)*(3/2) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb₀,abs_of_nonneg hc₀]
      exact mul_le_mul (mul_le_mul hx hb₁ hb₀ hδ) hc₁ hc₀ (by positivity)
    have h2 : |(b-1)*c|≤δ*(3/2) := by
      rw [abs_mul,abs_of_nonneg hc₀]
      exact mul_le_mul hy hc₁ hc₀ hδ
    have h3 : |1-d|≤δ := by rw [abs_sub_comm]; exact hm
    calc
      _ ≤ (|(a-1)*b*c|+(|(b-1)*c|+|c-1|))+|1-d| :=
        (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
      _ ≤ _ := by linarith only [h1,h2,h3,hz,hδ]
  have hEq : effectiveResourceGateWeight q m x y z = a*b*c/d := by
    have hm₀ : 0 < m := (div_pos_iff.mp hd₀).resolve_right (fun h=>not_lt_of_ge hq.le h.2) |>.1
    unfold effectiveResourceGateWeight a b c d
    field_simp [hq.ne',hm₀.ne']
  rw [hEq,div_sub_one hd₀.ne',abs_div,abs_of_nonneg hd₀.le]
  apply (div_le_iff₀ hd₀).mpr
  exact hnum.trans ((by linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0≤16*δ)]) : 8*δ≤16*δ*d)

def effectiveResourceWeightedMatrix (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    (D : ℝ) (α : ℝ→CutEdge g→CutFace T→ℝ) (t : ℝ) : Matrix (CutEdge g) (CutEdge g) ℝ :=
  fun e f=>D⁻¹*∑ a : CutFace T,
    if e ∈ physicalFace g T hw a ∧ f ∈ physicalFace g T hw a ∧ f ≠ e then α t e a else 0

set_option maxHeartbeats 2100000 in
theorem effective_resource_weighted_entry_close (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D δ : ℝ} (hD : 0<D)
    (α : ℝ→CutEdge g→CutFace T→ℝ) (t : ℝ)
    (hα : ∀ e a, e ∈ physicalFace g T hw a → |α t e a-1|≤δ) (e f : CutEdge g) :
    let base := effectiveOperatorMatrix (resourceOpEuclidean (physicalTransition g T hw D))
    0≤base e f ∧ |effectiveResourceWeightedMatrix g T hw D α t e f-base e f|≤δ*base e f := by
  classical
  intro base
  have hbase : base e f=(if sharePhysicalOffer g T hw e f then D⁻¹ else 0) :=
    physicalTransition_entry g T hw D e f
  rw [hbase]
  unfold effectiveResourceWeightedMatrix
  by_cases h : sharePhysicalOffer g T hw e f
  · obtain ⟨hne,a,ha,hf⟩ := h
    rw [ite_eq_left ⟨hne,a,ha,hf⟩,Finset.sum_eq_single a,ite_eq_left ⟨ha,hf,Ne.symm hne⟩]
    · refine ⟨inv_nonneg.mpr hD.le,?_⟩
      rw [show D⁻¹*α t e a-D⁻¹=D⁻¹*(α t e a-1) by ring,abs_mul,abs_of_nonneg (inv_nonneg.mpr hD.le),mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hα e a ha) (inv_nonneg.mpr hD.le)
    · intro b _ hba
      apply ite_eq_right
      rintro ⟨hb,hb',_⟩
      apply hba
      apply Subtype.ext
      exact offer_eq_of_two_edges (fun hh=>hne (Subtype.ext hh))
        ((mem_physicalFace g T hw b e).mp hb) ((mem_physicalFace g T hw b f).mp hb')
        ((mem_physicalFace g T hw a e).mp ha) ((mem_physicalFace g T hw a f).mp hf)
    · simp
  · rw [ite_eq_right h]
    have hz (a : CutFace T) : ¬(e ∈ physicalFace g T hw a ∧ f ∈ physicalFace g T hw a ∧ f≠e) :=
      fun hb=>h ⟨Ne.symm hb.2.2,a,hb.1,hb.2.1⟩
    simp [hz]

#print axioms effective_resource_gate_weight_close
#print axioms effective_resource_weighted_entry_close
end
end JSP960.TrueFourCycle
