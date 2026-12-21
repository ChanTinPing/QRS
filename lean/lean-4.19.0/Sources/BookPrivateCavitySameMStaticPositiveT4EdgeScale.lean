module

public import BookPrivateCavitySameMStaticPositiveT4MomentSqueeze
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.RemovalProcess
open scoped Topology
noncomputable section

def t4MeanScale (n : ℕ) : ℝ := (n.choose 2:ℝ)*t4Nominal n

theorem t4MeanScale_lower (n : ℕ) (hn : 2≤n) : (n:ℝ)/4≤t4MeanScale n := by
  unfold t4MeanScale t4Nominal
  rw [Nat.cast_choose_two, ←div_eq_mul_inv]
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hs : Real.sqrt (2*(n:ℝ))≤n := by
    have hSq := Real.sq_sqrt (show 0≤2*(n:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (2*(n:ℝ)),mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤(n:ℝ)-2 by linarith)]
  have hs0 : 0<Real.sqrt (2*(n:ℝ)) := by positivity
  apply (le_div_iff₀ hs0).mpr
  nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr hs),
    mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤(n:ℝ)-2 by linarith)]

theorem t4MeanScale_tendsto : Tendsto t4MeanScale atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  have hu : Tendsto (fun n : ℕ=>(n:ℝ)/4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  filter_upwards [(Filter.tendsto_atTop.mp hu) B,eventually_ge_atTop (2:ℕ)] with n hB hn
  exact hB.trans (t4MeanScale_lower n hn)

theorem t4_edgeMoment_small_first : Tendsto
    (fun n : ℕ=>(n.choose 2:ℝ)/(t4MeanScale n)^4) atTop (𝓝 0) := by
  have hUp : ∀ᶠ n : ℕ in atTop,
        (n.choose 2:ℝ)/(t4MeanScale n)^4 ≤ 256*((n:ℝ)⁻¹)^2 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hs := t4MeanScale_lower n hn
    have hd : 0<(n:ℝ)/4 := by positivity
    have hM : (n.choose 2:ℝ)≤(n:ℝ)^2 := by
      exact_mod_cast Nat.choose_le_pow n 2
    calc
      _ ≤ (n:ℝ)^2 / ((n:ℝ)/4)^4 :=
        div_le_div₀ (by positivity) hM (by positivity) (pow_le_pow_left₀ hd.le hs _)
      _ = _ := by field_simp; ring
  have hZ : Tendsto (fun n : ℕ=>256*((n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    have hI := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa using (hI.pow 2).const_mul (256:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
    (Eventually.of_forall (fun _=>by positivity)) hUp
def t4RankN (n : ℕ) : OutcomeLaw (ActualRank (physicalCompleteOffers n)) :=
  actualRankLaw (physicalCompleteOffers n)

def t4CountEdges (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : ℕ :=
  (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r).length

theorem t4_count_edges_le (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    t4CountEdges n r≤n.choose 2 := by
  let G := physicalCompleteGraph n
  let A := actualRankTerminal (physicalCompleteOffers n) G r
  have hs : A.toFinset⊆physicalCompleteEdges n := fun _ he =>
    mem_toList.mp (mem_of_mem_scan _ G (List.mem_toFinset.mp he))
  have hN : A.Nodup := scan_nodup _ G (Finset.nodup_toList _)
  change A.length≤n.choose 2
  rw [←physicalCompleteEdges_card,←List.toFinset_card_of_nodup hN]
  exact card_le_card hs

theorem t4_count_moment_four (n : ℕ) :
    mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)^4) =
    mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)) +
      14*t4EdgeChooseMean n 2+36*t4EdgeChooseMean n 3+24*t4EdgeChooseMean n 4 := by
  classical
  unfold t4EdgeChooseMean
  change mean (t4RankN n) _ = mean (t4RankN n) _ +
    14*mean (t4RankN n) (fun r=>((t4CountEdges n r).choose 2:ℝ))+
    36*mean (t4RankN n) (fun r=>((t4CountEdges n r).choose 3:ℝ))+
    24*mean (t4RankN n) (fun r=>((t4CountEdges n r).choose 4:ℝ))
  unfold mean
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  dsimp only
  rw [t4_fourth_choose_polynomial]
  ring

theorem t4_count_moment_two_lower (n : ℕ) :
    2*t4EdgeChooseMean n 2 ≤ mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)^2) := by
  classical
  change 2*mean (t4RankN n) (fun r=>((t4CountEdges n r).choose 2:ℝ)) ≤ _
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h := (t4RankN n).weight_nonneg r hr
  rw [←mul_left_comm,(show (2:ℝ)*((t4CountEdges n r).choose 2:ℝ)
      = (t4CountEdges n r:ℝ)^2-(t4CountEdges n r:ℝ) by rw [Nat.cast_choose_two]; ring)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) h

theorem t4_count_mean_upper (n : ℕ) :
    mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))≤(n.choose 2:ℝ) := by
  unfold mean
  calc
    _ ≤ ∑ r∈(t4RankN n).outcomes,(t4RankN n).weight r*(n.choose 2:ℝ) :=
      sum_le_sum (fun r hr=>mul_le_mul_of_nonneg_left (by exact_mod_cast t4_count_edges_le n r)
        ((t4RankN n).weight_nonneg r hr))
    _ = _ := by rw [←sum_mul,(t4RankN n).total,one_mul]

theorem t4_count_mean_pow_div (n k : ℕ) (u : ℝ) :
    mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/u)^k)
      = mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)^k)/u^k := by
  simp only [mean,div_eq_mul_inv,mul_pow,inv_pow,←mul_assoc,sum_mul]
end
end JSP960.BookPrivateCavity.SameM
