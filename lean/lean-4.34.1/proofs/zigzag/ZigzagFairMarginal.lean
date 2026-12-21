module

public import ZigzagRetainedIntensityWindow
@[expose] public section

/-! Specializing the retained intensity at the fair field controls the
unweighted complement and identifies the fair single marginal. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

theorem taggedMarginal_fair (R : ER.Edges n) (z : Label n b → ℝ) (s : Label n b) :
    taggedMarginal R (fun _ => 0) z s = fairTagged z s*(2:ℝ)^(inside s.val ∩ R).card := by
  unfold taggedMarginal fairTagged tiltedAbsence
  rw [field_normaliser_tag_ratio _ _ _ (inside_subset _)]
  simp only [exp_zero,show (1:ℝ)+1=2 by norm_num,prod_const,inv_pow]
  have c := card_sdiff_add_card_inter (inside s.val) R
  rw [inside_size,(mem_powersetCard.mp s.property).2] at c
  conv_rhs => rw [← c,pow_add]
  field_simp

theorem denseTagDeficit_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax ηmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hη : OrderAt u ηmax (-1)) (phase : a+p < 6/5)
    {C : ℝ} (Cpos : 0 < C) {ε : ℝ} (eps : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree R v ≤ D) →
      ∀ z : Label (u i) (b i) → ℝ, (∀ s, 0 ≤ z s ∧ z s ≤ zmax i) →
        (∑ s ∈ univ.filter (fun s => ¬retained R s), fairTagged z s) ≤ ε := by
  filter_upwards [retained_intensity_window h hz hη phase Cpos eps,hη.pos] with i w hi R legal card D ds deg z nn
  have H := w R legal card D ds deg (fun _ => 0) z (fun e _ => by simp only [abs_zero]; exact hi.le) nn
  simp only [zero_mul,sum_const_zero,zero_div,sub_zero] at H
  let T := (univ : Finset (Label (u i) (b i))).filter (retained R)
  let U := (univ : Finset (Label (u i) (b i))).filter (fun s => ¬retained R s)
  let f (s : Label (u i) (b i)) := fairTagged z s*(1+(inside s.val ∩ R).card)
  have r (s : Label (u i) (b i)) (hs : s ∈ T) : (2:ℝ)^(inside s.val ∩ R).card = 1+(inside s.val ∩ R).card := by
    have p : (inside s.val ∩ R).card ≤ 1 := (mem_filter.mp hs).2
    interval_cases (inside s.val ∩ R).card <;> norm_num
  have mx : (∑ s ∈ T, taggedMarginal R (fun _ => 0) z s) = ∑ s ∈ T, f s :=
    sum_congr rfl fun s hs => by unfold f; rw [taggedMarginal_fair,r s hs]
  have fx : fairIntensity z+(∑ e ∈ R, fairEdgeIntensity z e) = ∑ s, f s := by
    unfold f fairIntensity
    simp only [mul_add,mul_one,sum_add_distrib]
    simpa only [one_mul,sum_const,nsmul_eq_mul,mul_one] using
      congrArg ((∑ s, fairTagged z s) + ·) (fairEdgeIntensity_sum R z (fun _ => 1))
  rw [mx,fx,← (sum_filter_add_sum_filter_not univ (retained R) f),sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg] at H
  refine (sum_le_sum (g:=f) (fun s _ => ?_)).trans ((le_abs_self _).trans H)
  unfold f
  exact le_mul_of_one_le_right (by unfold fairTagged; positivity [(nn s).1]) (by simp)

end Response.Zigzag.Replica.FibreRepair
