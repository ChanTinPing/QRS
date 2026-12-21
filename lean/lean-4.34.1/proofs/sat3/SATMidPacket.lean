module

public import SATMidSymmetric
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public section

/-! A generator test for the operator norm in a real Hilbert space. -/

noncomputable section
namespace Response.SATSign.Middle
open Set Finsupp Finset
open scoped RealInnerProductSpace

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def packet (L : ι → ℝ) : Set (ι →₀ ℝ) :=
  {c | ∀ g : ι → ℝ, ∀ t : ℝ, 0 ≤ t → (∀ i, |g i| ≤ L i*t) →
    |linearCombination ℝ g c| ≤ t}

theorem packet_convex (L : ι → ℝ) : Convex ℝ (packet L) := by
  intro c hc d hd a b ha hb hab g t ht hg
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hc g t ht hg) ha)
    (mul_le_mul_of_nonneg_left (hd g t ht hg) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem packet_single {L : ι → ℝ} (hL : ∀ i, 0 < L i) (i : ι) {r : ℝ}
    (hr : |r| ≤ 1) : single i (r/L i) ∈ packet L := by
  intro g t ht hg
  rw [linearCombination_single,smul_eq_mul,abs_mul,abs_div,abs_of_pos (hL i)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hr (hL i).le) (hg i) (abs_nonneg _) (by
    have := hL i; positivity)).trans
  exact le_of_eq (by field_simp [(hL i).ne'])

theorem packet_scale {L : ι → ℝ} (hL : ∀ i, 0 < L i) (c : ι →₀ ℝ) :
    ∃ r : ℝ, 0 < r ∧ r • c ∈ packet L := by
  let m := ∑ i ∈ c.support, |c i| * L i
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hL i).le
  refine ⟨(m+1)⁻¹,by positivity,?_⟩
  intro g t ht hg
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (m+1)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < m+1)]
  rw [linearCombination_apply,Finsupp.sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : m ≤ m+1) ht)
  unfold m
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => by
    rw [smul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)

omit [CompleteSpace H] in
theorem packet_inner {L : ι → ℝ} {c : ι →₀ ℝ} (hc : c ∈ packet L)
    (v : ι → H) (z : H) {t : ℝ} (ht : 0 ≤ t) (hv : ∀ i, |⟪z,v i⟫| ≤ L i*t) :
    |⟪z,linearCombination ℝ v c⟫| ≤ t := by
  have hh := hc (fun i => ⟪z,v i⟫) t ht hv
  simpa only [linearCombination_apply,Finsupp.sum,inner_sum,real_inner_smul_right,
    smul_eq_mul] using hh

def Preserves (L : ι → ℝ) (v w : ι → H) : Prop :=
  ∀ z : H, ∀ t : ℝ, 0 ≤ t → (∀ i, |⟪z,v i⟫| ≤ L i*t) → ∀ i, |⟪z,w i⟫| ≤ L i*t

theorem Preserves.closure {L : ι → ℝ} (hL : ∀ i, 0 < L i) {v w : ι → H}
    (hw : Preserves L v w) (c : ι →₀ ℝ) (hc : c ∈ packet L) :
    linearCombination ℝ w c ∈ closure (linearCombination ℝ v '' packet L) := by
  by_contra h
  obtain ⟨f,t,hs,ht⟩ := geometric_hahn_banach_closed_point
    ((packet_convex L).linear_image (linearCombination ℝ v)).closure isClosed_closure h
  obtain ⟨z,rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  have ht₀ : 0 ≤ t := by
    have h₀ : (0 : ι →₀ ℝ) ∈ packet L := by
      intro _ _ h _
      simpa using h
    have h₁ := hs _ (subset_closure (mem_image_of_mem _ h₀))
    simpa using h₁.le
  have ha (i : ι) (r : ℝ) (hr : |r| ≤ 1) : r * ⟪z,v i⟫ ≤ L i * t := by
    have h₁ := hs _ (subset_closure (mem_image_of_mem _ (packet_single hL i hr)))
    rw [linearCombination_single,InnerProductSpace.toDual_apply_apply,real_inner_smul_right,
      div_mul_eq_mul_div] at h₁
    exact ((div_le_iff₀ (hL i)).mp h₁.le).trans_eq (mul_comm _ _)
  have hv (i : ι) : |⟪z,v i⟫| ≤ L i*t :=
    abs_le.mpr ⟨by linarith only [ha i (-1) (by norm_num)],by simpa using ha i 1 (by norm_num)⟩
  exact (not_lt_of_ge ((le_abs_self _).trans (packet_inner hc w z ht₀ (hw z t ht₀ hv)))) ht

theorem packet_norm {L : ι → ℝ} (hL : ∀ i, 0 < L i) {v w : ι → H}
    (hs : ∀ i j, ⟪w i,v j⟫ = ⟪v i,w j⟫) (hb : ∀ i, ‖w i‖ ≤ L i)
    (hw : Preserves L v w) (c : ι →₀ ℝ) :
    ‖linearCombination ℝ w c‖ ≤ ‖linearCombination ℝ v c‖ := by
  have hs' (x y : ι →₀ ℝ) :
      ⟪linearCombination ℝ w x,linearCombination ℝ v y⟫ =
      ⟪linearCombination ℝ v x,linearCombination ℝ w y⟫ := by
    simp only [linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,hs]
  have hb' (d : ι →₀ ℝ) (hd : d ∈ packet L) : ‖linearCombination ℝ w d‖ ≤ 1 := by
    let z := linearCombination ℝ w d
    have hz : ‖z‖*‖z‖ ≤ ‖z‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      exact (le_abs_self _).trans (packet_inner hd w z (norm_nonneg z) fun i =>
        (abs_real_inner_le_norm z (w i)).trans ((mul_le_mul_of_nonneg_left
          (hb i) (norm_nonneg z)).trans_eq (mul_comm _ _)))
    nlinarith only [hz,sq_nonneg (‖z‖-1)]
  obtain ⟨r,hr,hr'⟩ := packet_scale hL c
  have hh := symmetric_packet _ _ _ hs' (hw.closure hL) hb' hr'
  rwa [map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg hr.le,
    mul_le_mul_iff_right₀ hr] at hh

end Response.SATSign.Middle
