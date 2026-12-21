module

public import RegularPruned
public import RegularRates
@[expose] public section

/-! A bound on the number of cyclic sockets controls screening and
summability simultaneously. Only the longest forbidden cycle has to fit
inside the budget, even when many cycles share edges. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


namespace Ensemble
variable (E : Ensemble) {l : Filter ℕ}

def LengthBound (l : Filter ℕ) : Prop :=
  ∃ (B : (n : ℕ) → E.Sample n → ℕ) (C : ℝ) (err : ℕ → ℝ), Tendsto err l (𝓝 0) ∧
    ∀ᶠ n in l, (∑ ω, E.weight n ω * B n ω) ≤ C ∧
      (∀ ω i, E.count n ω i ≠ 0 → i ≤ B n ω) ∧
      (∑ ω, if (∀ i, E.count n ω i = 0) ∧ ¬E.keep n ω then E.weight n ω else 0) ≤ err n

private theorem markov (n : ℕ) (B : E.Sample n → ℕ) (C : ℝ)
    (h : (∑ ω, E.weight n ω * B ω) ≤ C) (J : ℕ) (hJ : 0 < J) :
    (∑ ω, if J ≤ B ω then E.weight n ω else 0) ≤ C / J := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum fun ω _ => ?_) h
  split
  next hω => exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hω) (E.nonneg n ω)
  rw [zero_mul]
  exact mul_nonneg (E.nonneg n ω) (Nat.cast_nonneg _)

theorem tail_of_length (h : E.LengthBound l) : E.Tail l := by
  obtain ⟨B,C,err,he,hb⟩ := h
  refine screen_tail_of_bound E.weight E.count E.keep C err he ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  filter_upwards [hb] with n hn
  refine le_trans ?_ (add_le_add (E.markov n (B n) C hn.1 J hJ) hn.2.2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have hw := E.nonneg n ω
  split
  next h =>
    by_cases hB : J ≤ B n ω
    · rw [ite_eq_left hB]
      split <;> linarith
    have hz (i : ℕ) : E.count n ω i = 0 := by
      by_contra hi
      have := hn.2.1 ω i hi
      exact hi (h.1 i (by omega))
    rw [ite_eq_right hB,ite_eq_left (And.intro hz h.2),zero_add]
  split_ifs <;> linarith

variable {d : ℕ} (project : (n : ℕ) → E.Sample n → Config d n)
    (X : (m n : ℕ) → Config d n → Fin m → ℕ)
    {r b : ℕ → ℝ}

theorem summable_of_length [l.NeBot] (mom : E.Joint project X r b l)
    (bound : E.LengthBound l) (nonneg : ∀ i, 0 ≤ b i) : Summable b := by
  obtain ⟨B,C,_,_,hb⟩ := bound
  obtain ⟨U,_,m⟩ := mom 0
  obtain ⟨J,hJ,hC⟩ : ∃ J : ℕ, 0 < J ∧ C / J < 1/2 := by
    obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (2*C))
    obtain ⟨hp,hq⟩ := max_lt_iff.mp hJ
    exact ⟨J,by exact_mod_cast hp,(div_lt_iff₀ hp).mpr (by linarith)⟩
  rw [← summable_nat_add_iff J]
  refine summable_of_sum_range_le (c := -log (1/2)) (fun i => nonneg _) fun M => ?_
  let f : Fin M ↪ Fin 0 ⊕ Fin (M+J) :=
    ⟨fun i => .inr ⟨i.val+J,Nat.add_lt_add_right i.isLt J⟩,by
      intro i j hij
      exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (Sum.inr.inj hij)))⟩
  let W := fun (n : ℕ) (ω : E.Sample n) => Sum.elim (U n ω)
    (fun i : Fin (M+J) => E.count n ω i)
  have hz := joint_step E.weight W E.nonneg _ (m (M+J)) (fun _ => 0)
    (univ.map f) ∅ (by simp) (fun _ => 0)
  simp only [prod_empty,mul_one,prod_map, f, poissonAtom,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    mul_one,← exp_sum,sum_neg_distrib] at hz
  have mass : Tendsto (fun n => ∑ ω, E.weight n ω) l (𝓝 1) := by
    simpa using m 0 ∅ (fun _ => 0)
  have h := mass.sub_const (C/J)
  have hle : 1 - C/J ≤ exp (-(∑ i : Fin M, b (i.val+J))) := by
    refine le_of_tendsto_of_tendsto h hz ?_
    filter_upwards [hb] with n hn
    refine le_trans (sub_le_sub_left (E.markov n (B n) C hn.1 J hJ) _) ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    by_cases hB : J ≤ B n ω
    · rw [ite_eq_left hB,sub_self]
      exact mul_nonneg (E.nonneg n ω) (prod_nonneg fun _ _ => by split <;> simp)
    rw [ite_eq_right hB,sub_zero]
    apply le_of_eq
    symm
    rw [prod_eq_one, mul_one]
    intro i _
    refine ite_eq_left ?_
    change E.count n ω (i.val+J) = 0
    by_contra hi
    have := hn.2.1 ω _ hi
    omega
  have hs : (1:ℝ)/2 ≤ exp (-(∑ i : Fin M, b (i.val+J))) :=
    (by linarith : (1:ℝ)/2 ≤ 1 - C/J).trans hle
  have ht := log_le_log (by norm_num) hs
  rw [log_exp] at ht
  rw [← Fin.sum_univ_eq_sum_range]
  linarith

theorem ban_summable {I : Type} [Fintype I] (x : I → ℝ)
    (mom : E.Joint project X r (firstBan ((d:ℝ)-1) x b) (admissible d))
    (bound : E.LengthBound (admissible d)) (hd : 1 ≤ d)
    (part : ∀ i, 0 ≤ b i ∧ b i ≤ 1 + traceExcess x i) :
    Summable (fun i => cycleRate ((d:ℝ)-1) i * b i) := by
  have : (admissible d).NeBot := by
    have h : Tendsto (fun n : ℕ => 2*n) atTop (admissible d) := by
      refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
      · exact tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
      · exact Eventually.of_forall fun n => (even_two.mul_right n).mul_left d
    exact h.neBot
  have hn : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hr (i : ℕ) : 0 ≤ cycleRate ((d:ℝ)-1) i := by unfold cycleRate; positivity
  have hb (i) : 0 ≤ firstBan ((d:ℝ)-1) x b i := by
    unfold firstBan
    split
    · exact mul_nonneg (hr i) ((part i).1.trans (part i).2)
    exact mul_nonneg (hr i) (part i).1
  have hs := E.summable_of_length project X mom bound hb
  refine hs.congr_atTop ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  simp [firstBan,not_lt.mpr hi]

end Ensemble
#print axioms Ensemble.ban_summable
#print axioms Ensemble.summable_of_length
#print axioms Ensemble.tail_of_length
end Response.Regular.PairingLimit
