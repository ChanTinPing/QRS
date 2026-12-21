module

public import BookPrivateCavitySameMStaticPositiveRootTemplateCap
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
noncomputable section

theorem t4_le_rooted_min {L : Type*} [Fintype L] [DecidableEq L]
    {c : ℝ} (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L))
    (h : ∀ D⊆univ \ R,c≤t4RootedLocalScale n p R E D) :
    c≤t4RootedMin n p R E := by
  have hm : t4RootedMin n p R E ∈ t4RootedLocalScales n p R E := min'_mem _ _
  obtain ⟨D,hD,en⟩ := mem_image.mp hm
  rw [←en]
  exact h D (mem_powerset.mp hD)

theorem t4_template_count_of_quotient_bound {K k n : ℕ} {σ c : ℝ} {G : Graph}
    (h : ¬t4RootedBoundedSizeBad K σ n G) (hk : k≤K) (hc : 0<c) (hp : 0≤t4CutP n)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (hE : ∀ e∈E,e.1<e.2)
    (ρ : Fin k→Fin n)
    (hSc : ∀ D⊆univ \ R,c≤t4RootedLocalScale n (t4CutP n) R E D) :
    t4RootedTemplateCount R ρ E G <
      (n:ℝ)^σ*(((n:ℝ)^(univ \ R).card*(t4CutP n)^E.card)/c) := by
  have hmin := t4_le_rooted_min n (t4CutP n) R E hSc
  refine (t4_no_bad_template_get_bound h hk R E hE ρ).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  exact div_le_div_of_nonneg_left (by positivity) hc hmin
end
end JSP960.BookPrivateCavity.SameM
