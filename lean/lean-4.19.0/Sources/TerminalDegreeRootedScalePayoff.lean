module

public import TerminalDegreeRootedChartCount
public import TerminalDegreeMarkedSpreadScale
@[expose] public section

/-! Pay the two actual cut-template rooted counting bills. The remaining
shape hypotheses are integer edge counts of the literal encoded recipe,
not estimates on random graphs. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM
noncomputable section

theorem degree_short_recipe_cut_count {K k n : ℕ} {σ D N : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1) (hD : D=(n:ℝ)*(t4CutP n)^2)
    (hD1 : 1≤D) (hN : 0<N)
    {ell δ : ℕ} (hδ : δ≤1)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (hE : ∀ e∈E,e.1<e.2)
    (ρ : Fin k→Fin n)
    (hFull : (n:ℝ)^(univ \ R).card*(t4CutP n)^E.card=N*D^ell/((n:ℝ)*(t4CutP n)^δ))
    (hProper : ∀ F⊆univ \ R,(exposedTestEdges E R F).card≤2*F.card+1-δ) :
    t4RootedTemplateCount R ρ E g / N ≤ (n:ℝ)^σ*D^ell/((n:ℝ)*t4CutP n) := by
  let c := (t4CutP n)^(1-δ)
  have hc : 0<c := pow_pos hp _
  have hSc : ∀ F⊆univ \ R,c≤t4RootedLocalScale n (t4CutP n) R E F := by
    intro F hF
    have hE' : (exposedTestEdges E R F).card≤2*F.card+(1-δ) := by
      have hh := hProper F hF
      omega
    have h := degree_root_scale_deficit hn hp hp1 hD hE'
    have hDpow : 1≤D^F.card := one_le_pow₀ hD1
    exact (le_mul_of_one_le_right hc.le hDpow).trans h
  have h := t4_template_count_of_quotient_bound hCut hk hc hp.le R E hE ρ hSc
  let M := (n:ℝ)^(univ \ R).card*(t4CutP n)^E.card
  have hq := degree_short_marked_quotient_bound hn hp hN hD1 hδ (show (t4CutP n)^(1-δ)≤c from le_rfl) hFull
  calc
    _≤((n:ℝ)^σ*(M/c))/N := div_le_div_of_nonneg_right h.le hN.le
    _=(n:ℝ)^σ*((M/c)/N) := by ring
    _≤(n:ℝ)^σ*(D^ell/((n:ℝ)*t4CutP n)) :=
      mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hn.le _)
    _=_:=by ring

theorem degree_long_recipe_cut_count {K k n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1) (hD : D=(n:ℝ)*(t4CutP n)^2)
    (hD1 : 1≤D) {ell δ : ℕ} (hδ : δ≤1) (hSmall : D^ell≤(n:ℝ)*t4CutP n)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (hE : ∀ e∈E,e.1<e.2)
    (ρ : Fin k→Fin n)
    (hFull : t4RootedLocalScale n (t4CutP n) R E (univ \ R)=
      D^ell/((n:ℝ)*(t4CutP n)^δ))
    (hCount : (n:ℝ)^(univ \ R).card*(t4CutP n)^E.card=
      t4RootedLocalScale n (t4CutP n) R E (univ \ R))
    (hProper : ∀ F⊆univ \ R,F≠univ \ R→(exposedTestEdges E R F).card≤2*F.card+1-δ) :
    t4RootedTemplateCount R ρ E g < (n:ℝ)^σ := by
  let c := D^ell/((n:ℝ)*(t4CutP n)^δ)
  have hD0 : 0<D := by linarith
  have hc : 0<c := by unfold c; positivity
  have hSc : ∀ F⊆univ \ R,c≤t4RootedLocalScale n (t4CutP n) R E F := by
    intro F hF
    by_cases he : F=univ \ R
    · rw [he,hFull]
    · have hE' : (exposedTestEdges E R F).card≤2*F.card+(1-δ) := by
        have hh := hProper F hF he
        omega
      have hBase := degree_root_scale_deficit hn hp hp1 hD hE'
      have hDpow : 1≤D^F.card := one_le_pow₀ hD1
      have hh : (t4CutP n)^(1-δ)≤t4RootedLocalScale n (t4CutP n) R E F :=
        (le_mul_of_one_le_right (pow_nonneg hp.le _) hDpow).trans hBase
      have hQ := degree_long_marked_quotient_bound hn hp hδ (Or.inr hh) hSmall
      exact (div_le_one ((pow_pos hp _).trans_le hh)).mp hQ
  have h := t4_template_count_of_quotient_bound hCut hk hc hp.le R E hE ρ hSc
  rw [hCount,hFull,show D^ell/((n:ℝ)*(t4CutP n)^δ)=c from rfl,div_self hc.ne',mul_one] at h
  exact h

#print axioms degree_short_recipe_cut_count
#print axioms degree_long_recipe_cut_count
end
end JSP960.TerminalDegreeAdaptive
