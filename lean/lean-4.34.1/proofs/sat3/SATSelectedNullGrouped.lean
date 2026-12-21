module

public import SATSelectedNullFinite
public import SATNullGroupedChecked
@[expose] public section

/-! Interpret a grouped integer row on the actual stationary channel. -/

noncomputable section
namespace Response.SATSign
open Finset
open Response.SAT
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior

private theorem selected_null_group_weight {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N t : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) (ht : t∈range (N-1)) :
    selectedNullWeight ν N t ≤ (nullFiniteWeight N (nullGroup t):ℝ)/nullVarianceScale := by
  obtain ⟨hgt, he | hg⟩ := nullGroup_representative ht
  · rw [he]
    exact selected_null_finite_weight hcal hfix hM hN₀ hN₁ ht
  apply selected_null_finite_weight_of_mixedCap hcal hN₀ hN₁ ht
  have ht' := mem_range.mp ht
  have hn : nullGroup t≠0 := by omega
  have hng : ¬nullGroup t<11 := by omega
  simp only [nullMixedCapUnits, ite_eq_right hn, dite_eq_right hng]
  exact ((Shape.mixed_anti ν t (by omega : 1≤N-t)).trans_eq (Shape.mean hcal _)).trans
    ((moment_antitone P (show nullGroup t+1≤t+1 by omega)).trans
      (nullPriorCapUnits_sound (by omega)))

/-- Each distinct exponent through ten is checked on its own. Beyond ten,
monotonicity of the prior moments bounds an entire group at its left endpoint. -/
theorem selected_null_grouped_harmonic {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) (hRow : nullGroupedRowOK N=true) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∀ t∈range (N-1), selectedNullWeight ν N t<L₃) ∧
      (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 := by
  let S := range (N-1)
  let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
  let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
  let W := selectedNullWeight ν N
  let V (a : ℕ) := (nullFiniteWeight N a:ℝ)/nullVarianceScale
  let η := nullCountWeight N
  let G (a : ℕ) := (nullRatioUnits N a:ℝ)/nullVarianceScale
  let c (t : ℕ) := 3*((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ)
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  obtain ⟨hl,hL,hm⟩ := nullGroupedRow_sound hRow
  have hL' : L₂≤L₃ := div_le_div_of_nonneg_right (by exact_mod_cast hL) hS.le
  have hV (a : ℕ) (ha : a∈nullGroups N) : V a<L₃ :=
    div_lt_div_of_pos_right (by exact_mod_cast hl a ha) hS
  have hW (t : ℕ) (ht : t∈S) : W t≤V (nullGroup t) :=
    selected_null_group_weight hcal hfix hM hN₀ hN₁ ht
  have hlt (t : ℕ) (ht : t∈S) : W t<L₃ := (hW t ht).trans_lt (hV _ (nullGroup_mem ht))
  refine ⟨hlt, ?_⟩
  have hRat (a : ℕ) (ha : a∈nullGroups N) : (V a-L₂)/(L₃-V a)≤G a := by
    have h := div_le_ceil ((nullFiniteWeight N a-nullL2Units N)*nullVarianceScale)
      (sub_pos.mpr (hl a ha))
    change _ ≤ (nullRatioUnits N a:ℝ) at h
    apply (le_div_iff₀ hS).mpr
    unfold V L₂ L₃
    push_cast at h
    convert h using 1
    field_simp [hS.ne', sub_ne_zero.mpr (show (nullL3Units N:ℝ)≠(nullFiniteWeight N a:ℝ) by
      exact ne_of_gt (show (nullFiniteWeight N a:ℝ)<(nullL3Units N:ℝ) by exact_mod_cast hl a ha))]
  have hTerm (t : ℕ) (ht : t∈S) : c t*((W t-L₂)/(L₃-W t))≤c t*G (nullGroup t) := by
    apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
    refine le_trans ?_ (hRat _ (nullGroup_mem ht))
    apply (div_le_div_iff₀ (sub_pos.mpr (hlt t ht)) (sub_pos.mpr (hV _ (nullGroup_mem ht)))).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hW t ht)) (sub_nonneg.mpr hL')]
  have hFold :
      (∑ t∈S, c t*G (nullGroup t))=(nullGroupedBill N:ℝ)/nullVarianceScale := by
    rw [← sum_fiberwise_of_maps_to (fun t ht => nullGroup_mem (N:=N) ht)]
    unfold nullGroupedBill
    push_cast
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro a ha
    have hEq (t : ℕ) (ht : t∈S.filter fun t=>nullGroup t=a) : G (nullGroup t)=G a :=
      congrArg G (mem_filter.mp ht).2
    rw [sum_congr rfl (fun t ht => congrArg (c t * ·) (hEq t ht)), ← sum_mul,
      nullGroup_fiber hN₁ ha, ← nullGroupCoeff_sum (by omega) ha]
    unfold G
    ring
  have hSigned : (∑ t∈S, c t*((W t-L₂)/(L₃-W t)))<0 :=
    (sum_le_sum hTerm).trans_lt (by rw [hFold]; exact div_neg_of_neg_of_pos (by exact_mod_cast hm) hS)
  let D : ℝ := (N:ℝ)*((N:ℝ)-1)*((N:ℝ)+1)
  have hn : (3:ℝ)≤N := by exact_mod_cast hN₀
  have hD : 0<D := by
    unfold D
    exact mul_pos (mul_pos (by linarith only [hn]) (by linarith only [hn])) (by linarith only [hn])
  have hEq : (∑ t∈S, c t*((W t-L₂)/(L₃-W t))) =
      D*(∑ t∈S, η t*(W t-L₂)/(L₃-W t)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    change c t*((W t-L₂)/(L₃-W t)) =
      D*(((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ)/(D/3)*(W t-L₂)/(L₃-W t))
    unfold c
    field_simp [hD.ne', sub_ne_zero.mpr (hlt t ht).ne']
  rw [hEq] at hSigned
  by_contra! hn'
  exact (not_lt_of_ge (mul_nonneg hD.le hn')) hSigned

/-- The selected low-end law satisfies every rounded finite harmonic row
from count three through count 1200. -/
theorem selected_null_harmonic_finite {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∀ t∈range (N-1), selectedNullWeight ν N t<L₃) ∧
      (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 := by
  by_cases h : N≤64
  · exact selected_null_harmonic_small hcal hfix hM hN₀ h
  exact selected_null_grouped_harmonic hcal hfix hM hN₀ hN₁ (nullGroupedRows_checked (by omega) hN₁)

theorem nullL2_floor (N : ℕ) : 0.014≤(nullL2Units N:ℝ)/nullVarianceScale := by
  let A : List (ℤ×ℤ) :=
    [(20,83480),(240,751508),(420,6406306),(680,6390002),(780,1360308),(850,866664),
     (890,4672926),(930,2097009),(990,2872461),(995,208205)]
  let D : ℤ := 1000^(N-2)
  let f (p : ℤ×ℤ) := (100*p.2*p.1^(N-2))/D
  have hD : 0<D := by unfold D; positivity
  have hp : ∀ p∈A, 0≤p.1 ∧ 0≤p.2 := by decide
  have hA : 0≤(A.map f).sum := by
    apply List.sum_nonneg
    intro w hw
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hw
    obtain ⟨h₁,h₂⟩ := hp p hp'
    exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₂) (pow_nonneg h₁ _)) hD.le
  have he : f (1000,1411201)=141120100 := by
    change (141120100*D)/D=141120100
    rw [mul_comm]
    exact Int.mul_ediv_cancel_left _ hD.ne'
  have h : (140000000:ℤ)≤nullL2Units N := by
    change _ ≤ ((A ++ [(1000,1411201)]).map f).sum
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, he]
    omega
  calc
    0.014 = ((140000000:ℤ):ℝ)/nullVarianceScale := by norm_num [nullVarianceScale]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [nullVarianceScale])

theorem nullL3_floor (N : ℕ) : 0.069≤(nullL3Units N:ℝ)/nullVarianceScale := by
  have h₁ : (0:ℤ)≤1090000000*94^(N-3)/100^(N-3) := Int.ediv_nonneg (by positivity) (by positivity)
  have h₂ : (0:ℤ)≤620000000*52^(N-3)/100^(N-3) := Int.ediv_nonneg (by positivity) (by positivity)
  have h : (690000000:ℤ)≤nullL3Units N := by unfold nullL3Units; omega
  calc
    0.069 = ((690000000:ℤ):ℝ)/nullVarianceScale := by norm_num [nullVarianceScale]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [nullVarianceScale])

/-- All counts at least three satisfy the selected-channel harmonic inequality.
Only the counts through 1200 use a finite integer replay. -/
theorem selected_null_harmonic_all_full {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ} (hN : 3≤N) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∀ t∈range (N-1), selectedNullWeight ν N t < L₃) ∧
    (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 := by
  by_cases h : N≤1200
  · exact selected_null_harmonic_finite hcal hfix hM hN h
  exact selected_null_harmonic_tail_full hcal hfix hM (lt_of_not_ge h) (nullL2_floor N) (nullL3_floor N)

theorem selected_null_harmonic_all {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ} (hN : 3≤N) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 :=
  (selected_null_harmonic_all_full hcal hfix hM hN).2

/-- The actual penalty dominates the rank-one count comparison. Its
exceptional direction has normalized squares given by the count weights. -/
theorem selected_null_rank_one {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ} (hN : 3≤N)
    (x : ℕ→ℝ) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∑ t∈range (N-1), (x t)^2)/L₃+
      (L₂⁻¹-L₃⁻¹)*(∑ t∈range (N-1), Real.sqrt (nullCountWeight N t)*x t)^2 ≤
      ∑ t∈range (N-1), (x t)^2/selectedNullWeight ν N t := by
  let S := range (N-1)
  let e (t : ℕ) := Real.sqrt (nullCountWeight N t)
  have he (t : ℕ) : (e t)^2=nullCountWeight N t :=
    Real.sq_sqrt (nullCountWeight_bounds (by omega) t).1
  have hNorm : ∑ t∈S, (e t)^2=1 := by
    simp_rw [he]
    exact nullCountWeight_total (by omega)
  have h₂ := (show (0:ℝ)<0.014 by norm_num).trans_le (nullL2_floor N)
  have h₃ := (show (0:ℝ)<0.069 by norm_num).trans_le (nullL3_floor N)
  obtain ⟨hlt,hBill⟩ := selected_null_harmonic_all_full hcal hfix hM hN
  apply nullHarmonic_rank_one S (selectedNullWeight ν N) e x h₂ h₃
    (fun _ ht => selected_null_weight_pos hcal ht) hlt hNorm
  simp_rw [he]
  exact hBill.le

/-- Count two has only the exceptional coordinate. -/
theorem selected_null_rank_one_two {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : mixed ν 2 0≤0.315) (x : ℝ) :
    x^2/((nullL2Units 2:ℝ)/nullVarianceScale)≤x^2/selectedNullWeight ν 2 0 := by
  have hW := selected_null_weight_pos hcal (N:=2) (t:=0) (by decide)
  apply div_le_div_of_nonneg_left (sq_nonneg x) hW
  have hL : nullL2Units 2=2712007000 := by decide +kernel
  rw [hL]
  norm_num [nullVarianceScale]
  linarith only [selected_null_count_two hcal hM]

end Response.SATSign
