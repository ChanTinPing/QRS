module

public import SATReverseActualTwoEnd
@[expose] public section

/-! On a genuine interior starting field, the actual signed local
update stays interior unless the corresponding derivative is zero.
Zero-valued constant branches never need an inverse endpoint charge. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

theorem physical_signs_active {U V C b x : ℝ} (hu : U∈Ico 0 1) (hv : V∈Ico 0 1)
    (hb : b∈Ico 0 1) (hc : C=1-U-V) (hc' : 0<C) (hx : x∈Ioo 0 1) :
    (let T := positiveSign U V C b; T.eval x∈Ioo 0 1 ∨ T.slope x=0) ∧
    (let T := negativeSign V b; T.eval x∈Ioo 0 1 ∨ T.slope x=0) := by
  dsimp only
  rw [positiveSign_eval,positiveSign_slope _ _ _ _ _ hc,negativeSign_eval,negativeSign_slope]
  let t := x*b
  have ht : t∈Ico 0 1 :=
    ⟨mul_nonneg hx.1.le hb.1,(mul_le_of_le_one_left hb.1 hx.2.le).trans_lt hb.2⟩
  have htv : t*V<1 :=
    (mul_le_of_le_one_right ht.1 hv.2.le).trans_lt ht.2
  have hd := sub_pos.mpr htv
  have hP : U+t*C<1-t*V := by
    have hm := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr ht.2)
    rw [hc]
    nlinarith only [hm]
  have hM : (1-t)*V<1-t*V := by linarith only [hv.2]
  constructor
  · by_cases hz : b=0
    · exact Or.inr (by simp [hz])
    · have hB := lt_of_le_of_ne hb.1 (Ne.symm hz)
      have hN := add_pos_of_nonneg_of_pos hu.1 (mul_pos (mul_pos hx.1 hB) hc')
      exact Or.inl ⟨div_pos hN hd,(div_lt_one hd).mpr hP⟩
  · by_cases hz : V=0
    · exact Or.inr (by simp [hz])
    · have hV := lt_of_le_of_ne hv.1 (Ne.symm hz)
      exact Or.inl ⟨div_pos (mul_pos (sub_pos.mpr ht.2) hV) hd,(div_lt_one hd).mpr hM⟩

theorem actual_signs_active {x : ℝ} (hx : x∈Ioo 0 1) :
    ∀ᵐ z ∂slopeSiblingLaw Boundary.prior Boundary.rate,
      ((slopePairAt z).1.eval x∈Ioo 0 1 ∨ (slopePairAt z).1.slope x=0) ∧
      ((slopePairAt z).2.eval x∈Ioo 0 1 ∨ (slopePairAt z).2.slope x=0) := by
  rw [← trueOrigin_physicalLaw,ae_map_iff]
  · refine Eventually.of_forall fun t => ?_
    exact physical_signs_active (bareRound.U_range t.1) (trueV_range t.1)
      (bareRound.U_range t.2) (true_c_balance t.1) (bareRound.C_pos t.1) hx
  · exact ((trueSibling_measurable.comp measurable_snd).prodMk
      (bareRound.measTwoBare.comp measurable_fst)).aemeasurable
  · unfold slopePairAt positiveSign negativeSign LeafMobius.eval LeafMobius.slope LeafMobius.den
    dsimp only
    exact ((measurableSet_Ioo.preimage (by unfold fieldU fieldV fieldC fieldW; fun_prop)).union
      (measurableSet_singleton 0 |>.preimage (by unfold fieldU fieldV fieldC fieldW; fun_prop))).inter
      ((measurableSet_Ioo.preimage (by unfold fieldV fieldW; fun_prop)).union
      (measurableSet_singleton 0 |>.preimage (by unfold fieldV fieldW; fun_prop)))

#print axioms actual_signs_active
end Response.SATModel.ReverseReport

