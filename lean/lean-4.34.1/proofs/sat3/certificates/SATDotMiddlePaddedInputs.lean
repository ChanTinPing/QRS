module

public import SATDotMiddleSelectedInputs
public import SATDotMiddlePadData0
public import SATDotMiddlePadData1
public import SATDotMiddlePadData2
public import SATDotMiddlePadData3
public import Mathlib.Tactic.FinCases
@[expose] public section

noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset Real
open Response.SAT
open Response.ER (Law)
open Response.SATModel.Boundary (prior regular in_box rate rate_pos rate_mem)

private def padValues : Fin 16→ℕ := ![5434157001489913057552331367461679,2534904160275160391515273066144124,1480306141185459902125355552308711,969520115323577881537202179758726,681197117357523928918491521486367,501987406995639951728281501663840,382937466718727468951776638310823,299897045160482639418623573874590,239767161864179609210496807528768,194918205072265476704882096856520,162820267755114863389861251709928,137099792436123188198433454761627,116133442495677544336664178154915,98789300040281927249908526969084,85970581685904585661044894910539,75099425499766724436282683502363]

private theorem pad_rows (s : Fin 16) :
    padRow compactOldUnits s = padValues s := by
  fin_cases s
  · exact padExact0
  · exact padExact1
  · exact padExact2
  · exact padExact3
  · exact padExact4
  · exact padExact5
  · exact padExact6
  · exact padExact7
  · exact padExact8
  · exact padExact9
  · exact padExact10
  · exact padExact11
  · exact padExact12
  · exact padExact13
  · exact padExact14
  · exact padExact15

private theorem pad_sum : (∑ s∈range 16,padRow compactOldUnits s)=13395504631355799140934909295402604 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [pad_rows]
  decide +kernel

theorem padded_baseline_exact :
    paddedBaseline compactOldUnits = 2208156261058576227788519489925060650 := by
  rw [paddedBaseline_split, compact_actual_baseline, pad_sum]

attribute [local irreducible] paddedBaseline paddedBeta roundedBeta jointDefect

theorem actual_joint_padded_on_box {ρ : Law} {ν : ChannelLaw} {d : ℝ}
    (hr : Regular ρ) (hbox : ρ∈SATModel.Field.Box)
    (hc : Calibrated ρ ν) (hd : 0<d) (hd' : 2*d≤12.80036)
    (hκ : 0.74≤physicalKappa d ν) :
    (∑ s∈range 96, ∑ t∈range 26,roundedBeta s t*jointDefect ρ ν s t)≤0.04739 := by
  have hβ (s : ℕ) (_ : s∈range 96) (t : ℕ) (_ : t∈range 110) :
      0≤paddedBeta s t ∧ paddedBeta s t≤jointCoeff s t := paddedBeta_sound s t
  have hLo (k : ℕ) : 0≤(compactOldUnits k:ℝ)/10^10 ∧
      (compactOldUnits k:ℝ)/10^10≤gramOldMoment ρ k :=
    ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),actual_compact_old_from_box hbox k⟩
  have he := joint_rounded_defect hr hc 96 110 paddedBeta
    (fun k=>(compactOldUnits k:ℝ)/10^10) hβ hLo
  rw [paddedBaseline_cast] at he
  have hSub :
      (∑ s∈range 96,∑ t∈range 26,roundedBeta s t*jointDefect ρ ν s t) ≤
        ∑ s∈range 96,∑ t∈range 110,paddedBeta s t*jointDefect ρ ν s t := by
    apply sum_le_sum
    intro s _
    have hh : (∑ t∈range 26,roundedBeta s t*jointDefect ρ ν s t) =
        ∑ t∈range 26,paddedBeta s t*jointDefect ρ ν s t :=
      sum_congr rfl fun t ht=>by rw [paddedBeta_on_head s t (mem_range.mp ht)]
    rw [hh]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by decide))
      (fun t _ _=>mul_nonneg (paddedBeta_sound s t).1 (jointDefect_nonneg hc s t))
  have hB : (paddedBaseline compactOldUnits:ℝ)=2208156261058576227788519489925060650 := by
    rw [padded_baseline_exact,Nat.cast_ofNat]
  have hK := (div_le_iff₀ (by positivity : 0<2*d)).2
    (by simpa only [actual_kappa_identity hr hc,mul_comm (2*d)] using hκ :
      0.74≤(priorHalf ρ-gramDiagonal ν)*(2*d))
  have hK' : 0.74/12.80036≤0.74/(2*d) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hd'
  have hV := scalar_price_chord hbox
  exact (hSub.trans he).trans (by linarith only [hB,hK,hK',hV])

/-- Taking extra powers only decreases a mixed moment. In particular m5
gives the weaker (but sufficient here) .361 North tail cutoff. -/
theorem mixed_tail_le_fifth (ν : ChannelLaw) {s t : ℕ} (hs : 5≤s) :
    mixed ν s t≤mixed ν 5 0 := by
  unfold mixed mono
  apply integral_mono
  · exact compact_int (by fun_prop)
  · exact compact_int (by fun_prop)
  · intro x
    change x.2.val^s*x.1.val^t≤x.2.val^5*x.1.val^0
    simp only [pow_zero,mul_one]
    have hE : x.2.val^s=x.2.val^5*x.2.val^(s-5) := by
      rw [← pow_add,Nat.add_sub_of_le hs]
    rw [hE,mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg x.2.property.1 _)
      ((mul_le_of_le_one_left (pow_nonneg x.1.property.1 _)
        (pow_le_one₀ x.2.property.1 x.2.property.2)).trans (pow_le_one₀ x.1.property.1 x.1.property.2))

private theorem selected_pad_rate_hi : 2*rate≤12.80036 := by
  have h := rate_mem.2
  change rate≤Response.SATModel.Field.hi at h
  norm_num [Response.SATModel.Field.hi,Response.SATModel.Field.upper] at h
  linarith only [h]

theorem selected_middle_padded_inputs {ν : ChannelLaw}
    (hc : Calibrated prior ν) (hκ : 0.74≤physicalKappa rate ν) (hM : mixed ν 2 0≤0.393) :
    (∀ s t : ℕ, 5≤s → mixed ν s t<0.361) ∧ mixed ν 3 0<0.3801 ∧
      (∑ s∈range 96,∑ t∈range 26,roundedBeta s t*jointDefect prior ν s t)≤0.04739 := by
  obtain ⟨h₁,h₂,_⟩ := selected_middle_inputs hc hκ hM
  exact ⟨fun _ _ hs=>(mixed_tail_le_fifth ν hs).trans_lt h₁,h₂,
    actual_joint_padded_on_box regular in_box hc rate_pos selected_pad_rate_hi hκ⟩

#print axioms padded_baseline_exact
#print axioms actual_joint_padded_on_box
#print axioms selected_middle_padded_inputs
end Response.SATSign.DotMoment
