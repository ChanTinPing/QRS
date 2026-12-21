module

public import ERHistoryConcentration
@[expose] public section

/-! A dual bound for replacing one conditional subtree. Keep each
untouched sibling's own one-colour absence factor until averaging. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ}

def distortion (P Q : ER.Law) := sInf {c : ℝ | 0 ≤ c ∧ Gap P Q c}

theorem distortion_gap (P Q : ER.Law) :
    0 ≤ distortion P Q ∧ Gap P Q (distortion P Q) := by
  have ne : {c : ℝ | 0 ≤ c ∧ Gap P Q c}.Nonempty := ⟨2,by norm_num,gap_initial P Q⟩
  refine ⟨le_csInf ne (fun _ hy => hy.1),?_⟩
  intro f L hL cf hl
  rcases hL.eq_or_lt with he|hp
  · simpa only [← he,zero_mul] using gap_initial P Q f L hL cf hl
  rw [mul_comm,← div_le_iff₀ hp]
  exact le_csInf ne fun c hc => (div_le_iff₀ hp).mpr
    ((hc.2 f L hL cf hl).trans_eq (mul_comm _ _))

theorem distortion_le {P Q : ER.Law} {c : ℝ} (hc : 0 ≤ c) (h : Gap P Q c) :
    distortion P Q ≤ c :=
  csInf_le ⟨0,fun _ hy => hy.1⟩ ⟨hc,h⟩

theorem distortion_self (P : ER.Law) : distortion P P = 0 := by
  refine le_antisymm (distortion_le le_rfl ?_) (distortion_gap _ _).1
  intro f L _ _ _
  simp

theorem miss_nn (hk : 2 ≤ k) (P : ER.Law) : 0 ≤ missOne k P :=
  (base_pos hk).le.trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (sub_le_self _ (scalar_bounds P).1) (Nat.cast_nonneg _)) _)

theorem one_gap (hk : 3 ≤ k) (R : ArrayLaw n) (P Q : ER.Law)
    {f : UnitInterval → ℝ} {L : ℝ} (hL : 0 ≤ L) (cf : Continuous f) (hl : LipTest f L) :
    |(∫ u, partialTest (by omega : 2 ≤ k) f P u ∂ER.joint R) -
     ∫ u, partialTest (by omega : 2 ≤ k) f Q u ∂ER.joint R| ≤
      variationFactor k L (distortion P Q) * ∏ i, missOne k (R i) := by
  have hk' : 2 ≤ k := by omega
  have hi (T : ER.Law) : Integrable (fun u => partialTest hk' f T u) (ER.joint R) :=
    (partial_cont hk' cf n T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Continuous (fun u : Inputs n =>
      variationFactor k L (distortion P Q) * avoiding k 1 (inputs u)) := by
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin n → UnitInterval) =>
        1 - ((1 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin n)) ?_
    intro i _
    fun_prop
  rw [← integral_sub (hi P) (hi Q)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hi P).sub (hi Q)).abs
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => one_input hk cf hL hl (distortion_gap P Q).2 u)).trans_eq ?_)
  rw [integral_const_mul,background_product]

theorem distortion_step (hk : 3 ≤ k) {J : Type} (U : J → ER.Law) {l : ℕ}
    (b : n+1 < l+1) (x : Fin (n+1) → J) (a : Fin (n+1)) (v : J) :
    distortion (messageLaw (by omega : 2 ≤ k) U (⟨⟨n+1,b⟩,x⟩ : Layer J l))
      (messageLaw (by omega : 2 ≤ k) U
        (⟨⟨n+1,b⟩,Function.update x a v⟩ : Layer J l)) ≤
        (6 * ∏ j, missOne k (U (x (a.succAbove j)))) * distortion (U (x a)) (U v) := by
  have hk' : 2 ≤ k := by omega
  have nn := (distortion_gap (U (x a)) (U v)).1
  have hf : 0 ≤ ∏ j, missOne k (U (x (a.succAbove j))) := prod_nonneg fun _ _ => miss_nn hk' _
  apply distortion_le (by positivity)
  intro f L hL cf hl
  let R : ArrayLaw (n+1) := U ∘ x
  let S : ArrayLaw (n+1) := U ∘ Function.update x a v
  have same : dropInput S a = dropInput R a := by
    funext j
    simp [dropInput,S,R,Fin.succAbove_ne]
  have at_a : S a = U v := by simp [S]
  have read (u : Fin (n+1) → J) :
      (∫ t, f t ∂(messageLaw hk' U (⟨⟨n+1,b⟩,u⟩ : Layer J l)).toMeasure) =
        outputTest hk' (U ∘ u) f := by
    rw [messageLaw,ProbabilityMeasure.toMeasure_map,integral_map
      (continuous_message hk' _).measurable.aemeasurable cf.aestronglyMeasurable]
    rfl
  rw [read,read,message_split hk' R a cf,message_split hk' S a cf,same,at_a]
  refine (one_gap hk (dropInput R a) (U (x a)) (U v) hL cf hl).trans ?_
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h : 6/(k:ℝ) * ((k:ℝ)-1) ≤ 6 := by field_simp; linarith
  change variationFactor k L (distortion (U (x a)) (U v)) *
      (∏ j, missOne k (U (x (a.succAbove j)))) ≤ _
  unfold variationFactor
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hL)
    (mul_nonneg nn hf)]

#print axioms distortion_step
end Response.ERLower.WordKernel
