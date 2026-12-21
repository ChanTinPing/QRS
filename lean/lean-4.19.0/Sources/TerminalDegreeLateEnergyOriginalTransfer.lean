module

public import TerminalDegreeLateEnergyCenter
public import BookSingleSurvivalGlobalRankLaw
public import BookPrivateCavitySameMStaticTrueDegreeNativeCarrier
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

theorem terminal_late_outcome_mean_eq {X : Type*} [Fintype X] [DecidableEq X]
    (P : OutcomeLaw X) (f : X→ℝ) :
    pathMean (nativeFiniteOutcomeLaw P) f=PrefixMixture.mean P f := by
  unfold pathMean nativeFiniteOutcomeLaw PrefixMixture.mean
  simp only [ite_mul,zero_mul]
  rw [←sum_filter,show univ.filter (fun x=>x∈P.outcomes)=P.outcomes from by ext a; simp]

theorem terminal_late_outcome_markov {X : Type*} (P : OutcomeLaw X) (f : X→ℝ) (t : ℝ)
    (ht : 0<t) (hf : ∀ x∈P.outcomes,0≤f x) :
    prob P (fun x=>decide (t<f x))≤PrefixMixture.mean P f/t := by
  apply (le_div_iff₀ ht).mpr
  unfold prob PrefixMixture.mean
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg _ hx)
  unfold bit
  by_cases h : t<f x
  · simpa [h] using h.le
  · simp [h,hf x hx]

theorem terminal_late_outcome_prob_le_one {X : Type*} (P : OutcomeLaw X) (b : X→Bool) :
    prob P b≤1 := by
  rw [←P.total]
  unfold prob
  apply sum_le_sum
  intro x hx
  have h := P.weight_nonneg _ hx
  cases b x <;> simp [bit,h]

theorem terminal_late_prefix_guarded_energy {V : Type*} [Fintype V] [Nonempty V]
    (T : Finset Offer) (H : ℕ) (g : Graph) (good : ℕ→Graph→Prop)
    (D Q : Graph→V→ℝ) (B : Graph→ℝ) (t : ℝ) (ht : 0<t)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw T G) (fun w=>∑ v,(D (suffixTerminal T G w) v-Q G v)^2)≤B G) :
    let P := prefixLaw T H g
    let p := PrefixMixture.mean P (fun w=>if traceGood good 0 g w then (1:ℝ) else 0)
    prob (mixedLaw T H g)
      (fun w=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w.1) w.2))))≤
      (1-p)+2/t*(prefixValue T good (fun G=>terminalVectorEnergy (Q G)) H 0 g+
        prefixValue T good B H 0 g) := by
  intro P p
  have hr : ∀ {H i : ℕ} {w : PrefixTrace H} {g : Graph},
      traceGood good i g w → good (i+H) (host g w) := by
    intro H
    induction H with
    | zero => intro i w g h; simpa [traceGood,host] using h
    | succ H ih =>
      intro i w g h
      have hh := ih h.2.2
      simpa only [host,show i+1+H=i+(H+1) from by omega] using hh
  have hProb (w : PrefixTrace H) :
      prob (suffixLaw T (host g w))
        (fun a=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) a))))≤
        (if traceGood good 0 g w then 0 else 1)+
        2/t*(if traceGood good 0 g w then terminalVectorEnergy (Q (host g w)) + B (host g w) else 0) := by
    by_cases hh : traceGood good 0 g w
    · simp only [hh,if_true,zero_add]
      let G := host g w
      let L := suffixLaw T G
      have hTr : good H G := by simpa [G] using hr hh
      have hB := hLate G hTr
      have hLoc := terminal_late_outcome_markov L
        (fun a=>terminalVectorEnergy (D (suffixTerminal T G a))) t ht
        (fun _ _=>terminal_vector_energy_nonneg _)
      refine hLoc.trans ?_
      apply (div_le_iff₀ ht).mpr
      have hMean :
          PrefixMixture.mean L (fun w=>terminalVectorEnergy (D (suffixTerminal T G w)))≤
            2*terminalVectorEnergy (Q G)+2*B G := by
        calc
          _ ≤ PrefixMixture.mean L (fun w=>2*terminalVectorEnergy (Q G)+
                2*∑ v,(D (suffixTerminal T G w) v-Q G v)^2) := by
              unfold PrefixMixture.mean
              exact sum_le_sum (fun a ha=>mul_le_mul_of_nonneg_left
                (terminal_vector_energy_of_predictor _ _) (L.weight_nonneg _ ha))
          _ = 2*terminalVectorEnergy (Q G)+2*PrefixMixture.mean L
              (fun w=>∑ v,(D (suffixTerminal T G w) v-Q G v)^2) := by
                unfold PrefixMixture.mean
                simp only [mul_add,sum_add_distrib,←sum_mul,L.total,one_mul]
                rw [mul_sum]
                ring_nf
          _ ≤ _ := by linarith only [hB]
      refine hMean.trans_eq ?_
      change 2*terminalVectorEnergy (Q G)+2*B G=(2/t*(terminalVectorEnergy (Q G)+B G))*t
      field_simp [ht.ne']
      ring
    · simpa [hh] using terminal_late_outcome_prob_le_one (suffixLaw T (host g w))
        (fun a=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) a))))
  unfold prob at ⊢
  change PrefixMixture.mean (mixedLaw T H g)
    (fun a=>bit (decide (t<terminalVectorEnergy (D (suffixTerminal T (host g a.1) a.2)))))≤_
  rw [mixedLaw,compound_mean (prefixLaw T H g) (fun w=>suffixLaw T (host g w))
    (fun w a=>bit (decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) a)))))]
  change PrefixMixture.mean P (fun w=>prob (suffixLaw T (host g w)) _ )≤_
  refine (sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hProb w) (P.weight_nonneg _ hw)) :
    PrefixMixture.mean P _≤PrefixMixture.mean P _).trans_eq ?_
  rw [prefixValue_eq_mixed_expectation,prefixValue_eq_mixed_expectation]
  have hBad : PrefixMixture.mean P (fun w=>if traceGood good 0 g w then (0:ℝ) else 1)=1-p := by
    have he : (fun w : PrefixTrace H=>if traceGood good 0 g w then (0:ℝ) else 1)=
        fun w=>1-(if traceGood good 0 g w then (1:ℝ) else 0) := by
      funext w
      split <;> norm_num
    rw [he]
    unfold PrefixMixture.mean
    simp only [mul_sub,mul_one,sum_sub_distrib,P.total,p,PrefixMixture.mean]
  have hSplit (w : PrefixTrace H) :
      (if traceGood good 0 g w then terminalVectorEnergy (Q (host g w))+B (host g w) else 0)=
      (if traceGood good 0 g w then terminalVectorEnergy (Q (host g w)) else 0)+
      (if traceGood good 0 g w then B (host g w) else 0) := by split <;> simp
  simp only [hSplit,PrefixMixture.mean,mul_add,sum_add_distrib]
  rw [←show PrefixMixture.mean P (fun w=>if traceGood good 0 g w then (0:ℝ) else 1)=1-p from hBad]
  unfold PrefixMixture.mean
  rw [mul_sum,mul_sum]
  simp only [mul_assoc]
  simp only [P,mul_assoc,mul_left_comm,mul_comm]

#print axioms terminal_late_prefix_guarded_energy
end
end JSP960.TerminalDegreeAdaptive
