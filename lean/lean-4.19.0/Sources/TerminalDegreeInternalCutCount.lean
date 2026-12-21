module

public import TerminalDegreeShortInternalQuotient
public import TerminalDegreeLongFullRoster
@[expose] public section

/-! Rooted cut payoff for the two real first-extra footprint kinds.
With a frozen short seed root, both the seed and extra resource are
positive tests. In a capped long suffix, the extra is the only one
beyond the two per true free birth. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM
noncomputable section

theorem degree_short_internal_cut_count {K k n ℓ : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (u : Fin k) (hu : ∀ v : Fin k,u≤v) (E : Finset (Fin k×Fin k))
    (hOrd : ∀ e∈E,e.1<e.2) (hRow : ∀ v,#({e∈E | e.2=v})≤2)
    (a : Fin k×Fin k) (ha : a.1<a.2) (haE : a∉E)
    (hE : E.card=2*ℓ+1) (hR : (univ \ ({u}:Finset (Fin k))).card=ℓ+1)
    (ρ : Fin k→Fin n) :
    t4RootedTemplateCount {u} ρ (insert a E) g < (n:ℝ)^σ*D^(ℓ+1) := by
  classical
  have hOri (e) (he : e∈insert a E) : e.1<e.2 := by
    rcases mem_insert.mp he with rfl|hh
    · exact ha
    · exact hOrd _ hh
  have hScale : ∀ F⊆univ \ ({u}:Finset (Fin k)),(1:ℝ)≤
      t4RootedLocalScale n (t4CutP n) {u} (insert a E) F := by
    intro F _
    have hQ := degree_short_internal_extra_quotient u hu E hOrd hRow a ha.ne F
    have hh := degree_root_scale_deficit hn hp hp1 hD (show
      (exposedTestEdges (insert a E) {u} F).card≤2*F.card+0 by simpa using hQ)
    simp only [pow_zero,one_mul] at hh
    exact (one_le_pow₀ hD1).trans hh
  have h := t4_template_count_of_quotient_bound hCut hk one_pos hp.le {u} _ hOri ρ hScale
  have hExp : (insert a E).card=2*(ℓ+1) := by rw [card_insert_of_not_mem haE,hE]; omega
  rw [hR,hExp,div_one] at h
  simpa [hD,mul_pow,←pow_mul] using h

theorem degree_long_internal_cut_count {K k n ℓ : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^ℓ*t4CutP n≤1)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (a : Fin k×Fin k)
    (hOrd : ∀ e∈E,e.1<e.2) (ha : a.1<a.2) (haE : a∉E)
    (hE : E.card=2*ℓ) (hR : (univ \ R).card=ℓ)
    (hFreeChild : ∀ e∈E,e.2∉R)
    (hRow : ∀ v∉R,#({e∈E | e.2=v})≤2)
    (hReach : ∀ v∉R,∃ x, (x=a.1 ∨ x=a.2) ∧ ReflTransGen (fun x y=>(y,x)∈E) x v)
    (ρ : Fin k→Fin n) :
    t4RootedTemplateCount R ρ (insert a E) g < (n:ℝ)^σ := by
  classical
  let c := D^ℓ*t4CutP n
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD1
  have hc : 0<c := mul_pos (pow_pos hD0 _) hp
  have hOri (e) (he : e∈insert a E) : e.1<e.2 := by
    rcases mem_insert.mp he with rfl|hh
    · exact ha
    · exact hOrd _ hh
  have hExp : (insert a E).card=2*ℓ+1 := by rw [card_insert_of_not_mem haE,hE]
  have hFull : (n:ℝ)^(univ \ R).card*(t4CutP n)^(insert a E).card=c := by
    unfold c
    rw [hExp,hR,hD,mul_pow,←pow_mul,pow_succ]
    ring
  have hScale : ∀ F⊆univ \ R,c≤t4RootedLocalScale n (t4CutP n) R (insert a E) F := by
    intro F hF
    by_cases hEq : F=univ \ R
    · rw [hEq,t4RootedLocalScale,degree_full_exposed,hFull]
    · have hQ := degree_internal_defect_proper_exposed R E a F hF hEq hFreeChild hRow hReach
      have hh := degree_root_scale_deficit hn hp hp1 hD (show
        (exposedTestEdges (insert a E) R F).card≤2*F.card+0 by simpa using hQ)
      simp only [pow_zero,one_mul] at hh
      exact hSmall.trans ((one_le_pow₀ hD1).trans hh)
  have h := t4_template_count_of_quotient_bound hCut hk hc hp.le R _ hOri ρ hScale
  rwa [hFull,div_self hc.ne',mul_one] at h

#print axioms degree_short_internal_cut_count
#print axioms degree_long_internal_cut_count
end
end JSP960.TerminalDegreeAdaptive
