module

public import BookSingleSurvivalPrefixCompletion
public import BookJointSurvivalAnneal
@[expose] public section

/-! # The exact mixed finite outcome law of a live prefix and fresh ranking -/
namespace JSP960.BookSingleSurvival.PrefixMixture
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open PrefixExpectation PrefixCompletion Catalog
open scoped BigOperators
set_option maxHeartbeats 1000000
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def mean {W : Type*} (law : OutcomeLaw W) (f : W → ℝ) : ℝ :=
  ∑ w ∈ law.outcomes, law.weight w * f w

theorem compound_mean {A : Type*} {B : A → Type*}
    (law : OutcomeLaw A) (next : (a : A) → OutcomeLaw (B a))
    (f : (a : A) → B a → ℝ) :
    mean (compoundLaw law next) (fun x => f x.1 x.2) =
      mean law (fun a => mean (next a) (f a)) := by
  unfold mean compoundLaw
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

/-- Every live triangle is chosen with equal probability. The single
`none` outcome is used only after actual early termination. -/
def liveChoice (T : Finset Offer) (g : Graph) : OutcomeLaw (Option Offer) := by
  classical
  let V := liveProposals T g
  exact if h : V.Nonempty then
    { outcomes := V.image some
      weight := fun _ => ((V.card:ℝ)⁻¹)
      weight_nonneg := fun _ _ => by positivity
      total := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injective _ (Option.some_injective Offer)]
        exact mul_inv_cancel₀ (by exact_mod_cast h.card_ne_zero) }
  else
    { outcomes := {none}, weight := fun _ => 1
      weight_nonneg := fun _ _ => by norm_num
      total := Finset.sum_singleton _ _ }

theorem liveChoice_mean (T : Finset Offer) (g : Graph) (f : Option Offer → ℝ) :
    mean (liveChoice T g) f = if (liveProposals T g).Nonempty then
      (∑ a ∈ liveProposals T g, f (some a))/(liveProposals T g).card else f none := by
  classical
  unfold liveChoice
  split
  · rename_i h
    simp only [dite_eq_left h,mean]
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some_injective Offer h),←Finset.mul_sum,div_eq_mul_inv,mul_comm]
  · rename_i h
    simp [dite_eq_right h,mean]

def PrefixTrace : ℕ → Type
  | 0 => Unit
  | n+1 => Σ _ : Option Offer, PrefixTrace n

def advance (g : Graph) : Option Offer → Graph
  | none => g
  | some a => removeOffer g a

def host : {n : ℕ} → Graph → PrefixTrace n → Graph
  | 0,g,_ => g
  | _+1,g,w => host (advance g w.1) w.2

def prefixLaw (T : Finset Offer) : (h : ℕ) → Graph → OutcomeLaw (PrefixTrace h)
  | 0,_ =>
    { outcomes := {()}, weight := fun _ => 1
      weight_nonneg := fun _ _ => by norm_num
      total := Finset.sum_singleton _ _ }
  | h+1,g => compoundLaw (liveChoice T g) (fun a => prefixLaw T h (advance g a))

/-- Keep exactly guarded, completed accepted prefixes. If the actual
chain has stopped before the designated cut, this event is false. -/
def traceGood (good : ℕ → Graph → Prop) : {h : ℕ} → ℕ → Graph → PrefixTrace h → Prop
  | 0,i,g,_ => good i g
  | _+1,i,g,w => good i g ∧ w.1.isSome ∧ traceGood good (i+1) (advance g w.1) w.2

theorem prefixValue_eq_mixed_expectation (T : Finset Offer) (good : ℕ → Graph → Prop)
    (q : Graph → ℝ) (h i : ℕ) (g : Graph) :
    prefixValue T good q h i g =
      mean (prefixLaw T h g) (fun w => if traceGood good i g w then q (host g w) else 0) := by
  induction h generalizing i g with
  | zero => simp [prefixValue, AnnealFixed.guardedQueryMass, mean, prefixLaw, traceGood, host]
            exact (Finset.sum_singleton
              (fun _ : PrefixTrace 0 => if good i g then q g else 0)
              (show PrefixTrace 0 from ())).symm
  | succ h ih =>
    let F (a : Option Offer) (w : PrefixTrace h) : ℝ :=
      if traceGood good (h:=h+1) i g ⟨a,w⟩ then q (host (n:=h+1) g ⟨a,w⟩) else 0
    change _ = mean (compoundLaw (liveChoice T g) (fun a => prefixLaw T h (advance g a)))
      (fun x => F x.1 x.2)
    rw [compound_mean _ _ F,liveChoice_mean]
    by_cases hg : good i g
    · simp only [prefixValue,AnnealFixed.guardedQueryMass,hg,Finset.notMem_empty, false_implies,
      implies_true, and_self, ite_true]
      by_cases hn : (liveProposals T g).Nonempty
      · rw [ite_eq_left hn]
        apply congrArg (fun u : ℝ => u / _)
        apply Finset.sum_congr rfl
        intro a _
        change prefixValue T good q h (i+1) (removeOffer g a) =
          mean (prefixLaw T h (advance g (some a))) _
        rw [ih]
        apply Finset.sum_congr rfl
        intro w _
        simp [F,traceGood,host,advance,hg]
      · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [ite_eq_right hn,hEmpty,Finset.sum_empty,zero_div]
        simp [F,mean,traceGood]
    · have hzero (a : Option Offer) :
          mean (prefixLaw T h (advance g a)) (fun w => if traceGood good (h:=h+1) i g ⟨a,w⟩
            then q (host (n:=h+1) g ⟨a,w⟩) else 0) = 0 := by
        simp [traceGood,hg,mean]
      have hzero' (a : Option Offer) : mean (prefixLaw T h (advance g a)) (F a) = 0 := hzero a
      simp [prefixValue,AnnealFixed.guardedQueryMass,hg,hzero']

def suffixCatalog (T : Finset Offer) (G : Graph) : List Offer :=
  (liveProposals T G).toList

abbrev SuffixRanks (T : Finset Offer) (G : Graph) :=
  Fin (Fintype.card (OfferType (suffixCatalog T G))) ≃ OfferType (suffixCatalog T G)

def suffixLaw (T : Finset Offer) (G : Graph) : OutcomeLaw (SuffixRanks T G) :=
  rankOutcomeLaw (Fintype.equivFin (OfferType (suffixCatalog T G))).symm

def suffixTerminal (T : Finset Offer) (G : Graph) (w : SuffixRanks T G) : Graph :=
  terminalGraph G Subtype.val w

/-- A uniformly selected live prefix, followed by a fresh uniform
ranking of precisely its live offers, not a common rank across hosts.
This is a finite law on the whole joint sample, not independent
averaging of terminal scores and the pre-cut guard. -/
def mixedLaw (T : Finset Offer) (h : ℕ) (g : Graph) :
    OutcomeLaw (Σ w : PrefixTrace h, SuffixRanks T (host g w)) :=
  compoundLaw (prefixLaw T h g) (fun w => suffixLaw T (host g w))

theorem mixed_expectation_ge_guards (T : Finset Offer) (good : ℕ → Graph → Prop)
    (f : Graph → ℝ) (hf : ∀ G, 0 ≤ f G) (h i : ℕ) (g : Graph) :
    prefixValue T good (fun G => mean (suffixLaw T G) (fun w => f (suffixTerminal T G w))) h i g ≤
      mean (mixedLaw T h g) (fun x => f (suffixTerminal T (host g x.1) x.2)) := by
  rw [prefixValue_eq_mixed_expectation,mixedLaw,compound_mean (prefixLaw T h g)
    (fun w => suffixLaw T (host g w)) (fun w r => f (suffixTerminal T (host g w) r))]
  apply Finset.sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw T h g).weight_nonneg w hw)
  dsimp only
  split
  · exact le_rfl
  · exact Finset.sum_nonneg (fun r hr => mul_nonneg ((suffixLaw T (host g w)).weight_nonneg r hr) (hf _))

end
end JSP960.BookSingleSurvival.PrefixMixture

