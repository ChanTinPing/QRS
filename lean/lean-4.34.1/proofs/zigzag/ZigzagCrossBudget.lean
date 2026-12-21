module

public import ZigzagResidueExponent
@[expose] public section

/-! The same one-edge budget pays for the exponential correction on
each residue and the subtraction on the common support. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {x b k f : ℕ}

theorem edgePrice_eq (hb : 2 ≤ b) (hx : b ≤ x) (z : ℝ) :
    edgePrice b x z = z*expected x b*(b.choose 2:ℝ)/(ER.pairs x).card := by
  let e : Fin x × Fin x := (⟨0,by omega⟩,⟨1,by omega⟩)
  have he : e ∈ ER.pairs x := mem_filter.mpr ⟨mem_univ _,by change 0 < (1:ℕ); decide⟩
  rw [← fairEdgeIntensity_const hb hx z he]
  unfold fairEdgeIntensity fairTagged
  rw [sum_const,nsmul_eq_mul]
  change _ = ((labelsAtEdge e b).card:ℝ)*(z/(2:ℝ)^(b.choose 2))
  rw [labelsAtEdge_card e he hb]
  unfold edgePrice
  ring

theorem exp_deficit {β : ℝ} (hβ : 0 ≤ β) :
    let z := 1-exp (-β)
    0 ≤ z ∧ z ≤ β ∧ β-z ≤ β^2 := by
  intro z
  have hz : 0 ≤ z := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hβ))
  have hl : z ≤ β := by unfold z; linarith only [add_one_le_exp (-β)]
  have hu : (1+β)*exp (-β) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),add_comm]
    exact add_one_le_exp _
  have he := mul_le_mul_of_nonneg_left hl hβ
  refine ⟨hz,hl,?_⟩
  unfold z at *
  linarith only [he,hu]

theorem edgePrice_mono {x' : ℕ} {z z' : ℝ} (hx : x ≤ x') (hz : 0 ≤ z) (h : z ≤ z') :
    edgePrice b x z ≤ edgePrice b x' z' := by
  unfold edgePrice
  refine div_le_div_of_nonneg_right (mul_le_mul h ?_ (by positivity) (hz.trans h)) (by positivity)
  exact_mod_cast Nat.choose_le_choose (b-2) (Nat.sub_le_sub_right hx 2)

theorem edge_budget (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (f : ℕ)
    {c : ℕ} (hc : c ≤ x) :
    let β := topTilt x k b
    let z := 1-exp (-β)
    let T := (f:ℝ)/(ER.pairs x).card
    let t := lowSingleField x k b f 1/2 + edgePrice b x z
    let u := edgePrice b c (z^2)
    let ε := β*k*(b.choose 2:ℝ)/(ER.pairs x).card
    0 ≤ z ∧ z ≤ β ∧ 0 ≤ T-t ∧ T-t ≤ ε ∧ 0 ≤ u ∧ u ≤ ε := by
  intro β z T t u ε
  have ht : β*expected x b = (k:ℝ) := topTilt_mul_expected hk hx
  have hβ : 0 ≤ β := by
    have hh : 0 < β*expected x b := by rw [ht]; positivity
    exact (pos_of_mul_pos_left hh (by unfold expected; positivity)).le
  obtain ⟨h₁,h₂,h₃⟩ := exp_deficit hβ
  have eq : ε = edgePrice b x (β^2) := by
    rw [edgePrice_eq hb hx,sq,mul_assoc β β,ht]
  have et : T-t = edgePrice b x (β-z) := by
    unfold T t lowSingleField
    rw [edgePrice_eq hb hx,edgePrice_eq hb hx,sub_mul β z,ht]
    ring
  rw [et,eq]
  have hz : 0 ≤ β-z := sub_nonneg.mpr h₂
  exact ⟨h₁,h₂,by unfold edgePrice; positivity,edgePrice_mono le_rfl hz h₃,
    by unfold u edgePrice; positivity,edgePrice_mono hc (sq_nonneg _) (pow_le_pow_left₀ h₁ h₂ 2)⟩

#print axioms edge_budget
end Response.Zigzag.Replica.FibreRepair
