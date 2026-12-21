module

public import BookPrivateCavitySameMStaticPositiveRootTemplateTransfer
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.RankPermutation
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open scoped BigOperators Topology Classical
noncomputable section

def t4ClassicalBit (P : Prop) : Bool := @decide P (Classical.propDecidable P)

theorem t4ClassicalBit_iff (P : Prop) : t4ClassicalBit P=true ↔ P :=
  Iff.of_eq (@decide_eq_true_eq P (Classical.propDecidable P))

theorem decidableBit_eq_t4ClassicalBit (P : Prop) [hP : Decidable P] :
    decide P=t4ClassicalBit P := by
  unfold t4ClassicalBit
  exact congrArg (fun D => @decide P D) (Subsingleton.elim hP _)

theorem t4_prob_finite_cover {I X : Type*} [Fintype I]
    (D : OutcomeLaw X) (P : X→Bool) (Q : I→X→Bool)
    (hCover : ∀ x, P x=true → ∃ i,Q i x=true) :
    prob D P≤∑ i,prob D (Q i) := by
  classical
  unfold prob
  rw [sum_comm]
  simp only [←mul_sum]
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg x hx)
  by_cases hp : P x=true
  · obtain ⟨i,hi⟩ := hCover x hp
    have h : bit (Q i x) ≤ ∑ j,bit (Q j x) :=
      single_le_sum (f:=fun j=>bit (Q j x))
        (fun j _=>by cases hq : Q j x <;> simp [bit,hq]) (mem_univ i)
    simpa only [hp,hi] using h
  · have hp' : P x=false := Bool.eq_false_iff.mpr hp
    rw [hp']
    simp only [bit,Bool.false_eq_true,if_false]
    exact sum_nonneg (fun j _=>by cases hq : Q j x <;> simp [hq])

theorem t4_prob_finite_function_tail {L X : Type*} [Fintype L]
    {n : ℕ} (hn0 : 0 < (n:ℝ)) (D : OutcomeLaw X) (good : X→Prop)
    (hit : (L→Fin n)→X→Prop) (q : ℝ)
    (hEach : ∀ ρ, prob D (fun r => t4ClassicalBit (good r ∧ hit ρ r))≤
      (n:ℝ)^(-(q+(Fintype.card L:ℝ)))) :
    prob D (fun r=>t4ClassicalBit (good r ∧ ∃ ρ,hit ρ r)) ≤ (n:ℝ)^(-q) := by
  classical
  let P (r : X) := t4ClassicalBit (good r ∧ ∃ ρ,hit ρ r)
  let Q (ρ : L→Fin n) (r : X) := t4ClassicalBit (good r ∧ hit ρ r)
  have hCov (x : X) (hx : P x=true) : ∃ ρ,Q ρ x=true := by
    have h' : good x ∧ ∃ ρ,hit ρ x := (t4ClassicalBit_iff _).mp hx
    obtain ⟨hh,ρ,ht⟩ := h'
    exact ⟨ρ,(t4ClassicalBit_iff _).mpr ⟨hh,ht⟩⟩
  calc
    prob D P ≤ ∑ ρ,prob D (Q ρ) := t4_prob_finite_cover D P Q hCov
    _ ≤ ∑ _ρ : L→Fin n,(n:ℝ)^(-(q+(Fintype.card L:ℝ))) :=
      sum_le_sum (fun ρ _=>hEach ρ)
    _ = (n:ℝ)^(-q) := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
        ←Real.rpow_natCast (n:ℝ) (Fintype.card L),← Real.rpow_add hn0]
      congr 1
      ring

attribute [local irreducible] physicalCompleteOffers physicalCompleteGraph t4ActualPrefixHost t4ActualPrefixTrace t4RootedTemplateCount actualRankLaw
theorem t4_prefix_uniform_roots_rank {L : Type*} [Fintype L] [DecidableEq L]
    {n : ℕ} (hn0 : 0 < (n:ℝ)) (R : Finset L) (E : Finset (L×L))
    (good : ℕ→Graph→Prop) (d q : ℝ)
    (hEach : ∀ ρ : L→Fin n,
      guardedHostMean (physicalCompleteOffers n) good
        (fun G=>if d≤t4RootedTemplateCount R ρ E G then 1 else 0)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n)≤(n:ℝ)^(-(q+(Fintype.card L:ℝ)))) :
    prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
      (traceGood good 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
       ∃ ρ : L→Fin n,d≤t4RootedTemplateCount R ρ E (t4ActualPrefixHost n r))) ≤ (n:ℝ)^(-q) := by
  let A := ActualRank (physicalCompleteOffers n)
  let D : OutcomeLaw A := actualRankLaw (physicalCompleteOffers n)
  let P (r : A) := traceGood good 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r)
  let H (ρ : L→Fin n) (G : Graph) := d≤t4RootedTemplateCount R ρ E G
  let Q (ρ : L→Fin n) (r : A) := H ρ (t4ActualPrefixHost n r)
  have hE : ∀ ρ : L→Fin n,
      prob D (fun r=>t4ClassicalBit (P r ∧ Q ρ r))≤(n:ℝ)^(-(q+(Fintype.card L:ℝ))) := by
    intro ρ
    have hm : prob D (fun r=>t4ClassicalBit (P r ∧ Q ρ r)) =
        guardedHostMean (physicalCompleteOffers n) good
          (fun G=>if H ρ G then 1 else 0)
          (lowerCommonSteps n) 0 (physicalCompleteGraph n) :=
      by
        have hF : (fun r : A=>t4ClassicalBit (P r ∧ Q ρ r)) =
            (fun r : A=>decide (P r ∧ Q ρ r)) :=
          funext (fun r=> (decidableBit_eq_t4ClassicalBit _).symm)
        rw [hF]
        exact t4_prefix_guarded_event_exact n good (H ρ)
    rw [hm]
    exact hEach ρ
  change prob D (fun r=>t4ClassicalBit (P r ∧ ∃ ρ,Q ρ r))≤_
  exact t4_prob_finite_function_tail (L:=L) (X:=A) (n:=n) hn0 D P Q q hE

theorem t4_actual_rooted_template_uniform {L : Type*} [Fintype L] [DecidableEq L]
    {a : ℝ} (ha : 0<a) (R : Finset L) (E : Finset (L×L)) (rank : L→ℕ)
    (hRank : ∀ e∈E,rank e.1<rank e.2) (q σ : ℝ) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0<c →
      (∀ D⊆univ \ R,c≤(n:ℝ)^D.card*(t4CutP n)^(exposedTestEdges E R D).card) →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
        (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r)
        ∧ ∃ ρ : L→Fin n,
          (n:ℝ)^σ*(((n:ℝ)^(univ \ R).card*(t4CutP n)^E.card)/c) ≤
            t4RootedTemplateCount R ρ E (t4ActualPrefixHost n r)))≤(n:ℝ)^(-q) := by
  filter_upwards [t4_guarded_rooted_template_actual_cut ha R E rank hRank
      (q+(Fintype.card L:ℝ)) σ hσ,eventually_ge_atTop (1:ℕ)] with n hn hN
  intro c hc hMin
  exact t4_prefix_uniform_roots_rank (by exact_mod_cast (show 0<n by omega))
    R E (t4ActualGood n a) _ q (fun ρ=>hn ρ c hc hMin)
end
end JSP960.BookPrivateCavity.SameM
