module

public import TrueFourCyclePrefixCenterJensen
@[expose] public section

/-! Stopped finite vector Jensen on one later accepted-prefix
law. The earlier observation is a function of the later history, not
of the host alone. Compare the right-hand reward with the earlier
stopped moment using the actual two-cut tower identity. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section

private theorem prefix_zero_mean (T : Finset Offer) (g : Graph) (f : PrefixTrace 0 → ℝ) :
    mean (prefixLaw T 0 g) f = f () := by
  change (∑ w ∈ ({()} : Finset Unit), 1 * f w) = f ()
  rw [Finset.sum_singleton,one_mul]

theorem finite_mean_square_jensen {W : Type*} (P : OutcomeLaw W) (f : W→ℝ) :
    (mean P f)^2 ≤ mean P (fun w=> (f w)^2) := by
  let m := mean P f
  have h : 0 ≤ ∑ w∈P.outcomes, P.weight w*(f w-m)^2 :=
    sum_nonneg fun w hw=>mul_nonneg (P.weight_nonneg w hw) (sq_nonneg _)
  have hE : (∑ w∈P.outcomes, P.weight w*(f w-m)^2) =
      (∑ w∈P.outcomes, P.weight w*(f w)^2)-m^2 := by
    calc
      _ = ∑ w∈P.outcomes, (P.weight w*(f w)^2-
          (2*m)*(P.weight w*f w)+P.weight w*m^2) :=
        sum_congr rfl (fun w _=>by ring)
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,P.total,one_mul]
        change (∑ w∈P.outcomes,P.weight w*(f w)^2)-(2*m)*m+m^2 = _
        ring
  rw [hE] at h
  exact sub_nonneg.mp h

theorem finite_mean_square_center_jensen {W : Type*}
    (P : OutcomeLaw W) (f : W→ℝ) (a : ℝ) :
    (mean P f-a)^2 ≤ mean P (fun w=> (f w-a)^2) := by
  have h := finite_mean_square_jensen P (fun w=>f w-a)
  have he : mean P (fun w=>f w-a)=mean P f-a := by
    unfold mean
    simp only [mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul]
  simpa only [he] using h

theorem finite_stopped_forecast_vector_jensen
    {A V : Type*} [Fintype V] {B : A → Type*}
    (P : OutcomeLaw A) (K : ∀ a, OutcomeLaw (B a))
    (good : A → Bool) (old : A → V → ℝ)
    (f : ∀ a, B a → V → ℝ) :
    mean P (fun a=> if good a then
        ∑ x, (mean (K a) (fun b=> f a b x)-old a x)^2 else 0) ≤
      mean P (fun a=> mean (K a) (fun b=> if good a then
        ∑ x, (f a b x-old a x)^2 else 0)) := by
  unfold mean
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg a ha)
  cases hg : good a
  · simp [hg]
  · have hTrue (z : ℝ) : (if good a then z else 0)=z := ite_eq_left hg
    simp only [hTrue]
    calc
      _ ≤ ∑ x, ∑ b∈(K a).outcomes,(K a).weight b*(f a b x-old a x)^2 :=
        sum_le_sum fun x _=>finite_mean_square_center_jensen (K a) (fun b=>f a b x) (old a x)
      _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem accepted_prefix_stopped_forecast_vector_jensen
    {V : Type*} [Fintype V] (T : Finset Offer) (s : ℕ) (g : Graph)
    (good : PrefixTrace s → Bool) (old : PrefixTrace s → V → ℝ)
    (f : Graph → V → ℝ) :
    mean (prefixLaw T s g) (fun w=> if good w then
      ∑ x, (mean (suffixLaw T (host g w)) (fun r=>f (suffixTerminal T (host g w) r) x)-old w x)^2
        else 0) ≤
    mean (prefixLaw T s g) (fun w=> mean (suffixLaw T (host g w)) (fun r=> if good w then
      ∑ x, (f (suffixTerminal T (host g w) r) x-old w x)^2 else 0)) :=
  finite_stopped_forecast_vector_jensen (prefixLaw T s g)
    (fun w=>suffixLaw T (host g w)) good old
    (fun w r=>f (suffixTerminal T (host g w) r))

open JSP960.TerminalInvariants JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.GlobalRankLaw

private theorem prefix_compound_mean {A : Type*} {B : A → Type*}
    (law : OutcomeLaw A) (next : (a : A) → OutcomeLaw (B a))
    (f : (Σ a, B a) → ℝ) :
    mean (compoundLaw law next) f =
      mean law (fun a => mean (next a) (fun b => f ⟨a,b⟩)) :=
  compound_mean law next (fun a b => f ⟨a,b⟩)

theorem accepted_prefix_suffix_mean_tower
    (T : Finset Offer) (s : ℕ) (g : Graph) (hg : g.Nodup) (f : Graph → ℝ)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    mean (prefixLaw T s g) (fun w=> mean (suffixLaw T (host g w))
        (fun r=>f (suffixTerminal T (host g w) r))) =
      mean (suffixLaw T g) (fun r=>f (suffixTerminal T g r)) := by
  have hs := mixed_terminal_mean_eq_one_rank T s g hg f e
  have h0 := mixed_terminal_mean_eq_one_rank T 0 g hg f e
  rw [mixedLaw,prefix_compound_mean] at hs h0
  rw [hs,←h0]
  exact prefix_zero_mean T g _

/-- Preserve the early guard and score, even when neither is a function
of the later host alone. Earlier prefix and later kernel are both genuine. -/
theorem two_cut_stopped_forecast_vector_jensen
    {V : Type*} [Fintype V] (T : Finset Offer) (L h : ℕ) (g : Graph) (hg : g.Nodup)
    (good : PrefixTrace L → Bool) (old : PrefixTrace L → V → ℝ)
    (f : Graph → V → ℝ) {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    mean (prefixLaw T L g) (fun w=> mean (prefixLaw T h (host g w)) (fun v=>
      if good w then ∑ x, (mean (suffixLaw T (host (host g w) v))
        (fun r=>f (suffixTerminal T (host (host g w) v) r) x)-old w x)^2 else 0)) ≤
    mean (prefixLaw T L g) (fun w=>mean (suffixLaw T (host g w)) (fun r=>
        if good w then ∑ x,(f (suffixTerminal T (host g w) r) x-old w x)^2 else 0)) := by
  unfold mean
  apply sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw T L g).weight_nonneg w hw)
  let G := host g w
  let F (H : Graph) : ℝ := if good w then ∑ x,(f H x-old w x)^2 else 0
  exact (accepted_prefix_stopped_forecast_vector_jensen T h G (fun _=>good w) (fun _=>old w) f).trans_eq
    (accepted_prefix_suffix_mean_tower T h G (host_nodup g hg w) F e)

def concatAcceptedPrefix (h : ℕ) : {L : ℕ} → PrefixTrace L → PrefixTrace h → PrefixTrace (h+L)
  | 0, _, v => v
  | _+1, w, v => ⟨w.1,concatAcceptedPrefix h w.2 v⟩

theorem concat_accepted_prefix_host (h L : ℕ) (g : Graph)
    (w : PrefixTrace L) (v : PrefixTrace h) :
    host g (concatAcceptedPrefix h w v) = host (host g w) v := by
  induction L generalizing g with
  | zero => rfl
  | succ L ih => exact ih (JSP960.BookSingleSurvival.PrefixMixture.advance g w.1) w.2

theorem concat_accepted_prefix_mean (T : Finset Offer) (h L : ℕ) (g : Graph)
    (f : PrefixTrace (h+L) → ℝ) :
    mean (prefixLaw T (h+L) g) f =
      mean (prefixLaw T L g) (fun w=>mean (prefixLaw T h (host g w))
        (fun v=>f (concatAcceptedPrefix h w v))) := by
  induction L generalizing g with
  | zero =>
    rw [prefix_zero_mean]
    rfl
  | succ L ih =>
    change mean (compoundLaw (liveChoice T g) (fun a=>prefixLaw T (h+L) (JSP960.BookSingleSurvival.PrefixMixture.advance g a)))
      (fun z=>f ⟨z.1,z.2⟩) =
      mean (compoundLaw (liveChoice T g) (fun a=>prefixLaw T L (JSP960.BookSingleSurvival.PrefixMixture.advance g a)))
        (fun z=>mean (prefixLaw T h (host (JSP960.BookSingleSurvival.PrefixMixture.advance g z.1) z.2))
          (fun v=>f ⟨z.1,concatAcceptedPrefix h z.2 v⟩))
    rw [prefix_compound_mean,prefix_compound_mean]
    apply congrArg (mean (liveChoice T g))
    funext a
    exact ih (JSP960.BookSingleSurvival.PrefixMixture.advance g a) (fun v=>f ⟨a,v⟩)

#print axioms two_cut_stopped_forecast_vector_jensen
#print axioms concat_accepted_prefix_mean

#print axioms accepted_prefix_stopped_forecast_vector_jensen
end
end JSP960.TrueFourCycle
