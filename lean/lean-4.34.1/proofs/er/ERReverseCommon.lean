module

public import ERReverseHalf
@[expose] public section

/-! Any supported history has positive wildcard mass at finite
cutoff. Since the scalar mean is below one, one such history also
admits every hard colour. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

theorem message_lower (big : 3 ≤ k) (j : Z l) (u : Inputs j.val) :
    (1-2/(k:ℝ))^l ≤ (message hk u).val := by
  have large : (3:ℝ) ≤ k := by exact_mod_cast big
  have kp : (0:ℝ) < k := by linarith
  have lo : 0 < 1-2/(k:ℝ) := sub_pos.mpr ((div_lt_iff₀ kp).mpr (by linarith))
  have hi : 1-2/(k:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have miss : (1-2/(k:ℝ))^l ≤ avoiding k 2 (inputs u) := by
    refine (pow_le_pow_of_le_one lo.le hi (show j.val ≤ l by omega)).trans ?_
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,Nat.cast_ofNat]
    conv_lhs => rw [← Fintype.card_fin j.val,← card_univ,← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => lo.le) fun i _ => sub_le_sub_left
      (div_le_div_of_nonneg_right ?_ kp.le) _
    linarith only [(u i).property.1]
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have card : ({a,b} : State k).card = 2 := by simp [a,b]
  have pay : avoiding k 2 (inputs u) ≤ Y k (inputs u) := by
    have eq := all_missed hk (inputs u) ({a,b} : State k)
    rw [card] at eq
    rw [← eq]
    refine eval_mono _ (inputs_mem _) _ _ fun s => ?_
    by_cases h : ({a,b} : State k) ⊆ s
    · have h' := card_le_card h
      rw [card] at h'
      simp [missed,h,ER.many,h']
    simp [missed,h,ER.many]
    split <;> norm_num
  have bd := ER.bounds hk _ (inputs_mem u)
  exact (miss.trans pay).trans ((le_div_iff₀ (z_pos hk u)).mpr
    (mul_le_of_le_one_right bd.1 bd.2.2))

theorem wild_positive (hs : Stationary hk H.ν H.U hd H.build) (big : 3 ≤ k)
    (z : H.J) (hz : 0 < H.ν.w z) : 0 < wild (H.U z) := by
  let c := (1-2/(k:ℝ))^l
  have large : (3:ℝ) ≤ k := by exact_mod_cast big
  have kp : (0:ℝ) < k := by linarith
  have pc : 0 < c := pow_pos (sub_pos.mpr ((div_lt_iff₀ kp).mpr (by linarith))) l
  have le : H.ν.w z * c ≤ H.ν.w z * wild (H.U z) := by
    have left := hs z (fun _ => c) continuous_const
    have right := hs z (fun u => u.val) continuous_subtypeVal
    simp only [integral_const,probReal_univ,one_smul] at left
    rw [← left,wild,← right]
    refine Probe.mono _ fun j => raw_mono _ _
      (fun h => ?_) (fun h => ?_) (fun h u => ?_)
    · split <;> exact continuous_const
    · split
      · exact continuous_subtypeVal.comp (continuous_message hk _)
      exact continuous_const
    split
    · exact message_lower hk big j u
    exact le_rfl
  exact pc.trans_le (le_of_mul_le_mul_left le hz)

theorem common_reverse {P : ER.Law} (good : Exact hk hd P H)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1)) :
    ∃ z, ∀ i, 0 < halfMass hk H (z,i) := by
  have big : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith [win.size])
  have lt : wild P < 1 :=
    small.trans_lt ((div_lt_iff₀ (by linarith [win.size] : 0 < (k:ℝ)-1)).mpr
      (by linarith [win.size]))
  obtain ⟨z,hz,h⟩ : ∃ z, 0 < H.ν.w z ∧ wild (H.U z) < 1 := by
    by_contra! h
    apply lt.not_ge
    have eq : avg H.ν (fun i => wild (H.U i)) = wild P := good.1 _ continuous_subtypeVal
    rw [← eq,← H.ν.total,avg]
    refine sum_le_sum fun i _ => ?_
    rcases (H.ν.nonneg i).eq_or_lt with he|he
    · rw [← he,zero_mul]
    exact le_mul_of_one_le_right he.le (h i he)
  refine ⟨z,fun i => mul_pos hz ?_⟩
  cases i with
  | none =>
    simp only [letterProb,theta_blank]
    exact wild_positive hd hk H good.2 big z hz
  | some a =>
    change 0 < ∫ t : UnitInterval, (1-t.val)/(k:ℝ) ∂(H.U z).toMeasure
    have int : Integrable (fun s : UnitInterval => s.val) (H.U z).toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_div,integral_sub (integrable_const _) int]
    simp only [integral_const,probReal_univ,one_smul]
    exact div_pos (sub_pos.mpr h) (by exact_mod_cast (show 0 < k by omega))

#print axioms common_reverse
end Response.ERLower.WordKernel
