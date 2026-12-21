module

public import Response.Cube.Signal
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock

variable {d n m : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {C : Finset (Finset (Edge d))} {j : Fin d} {e : Edge d}
    {x : K → ℝ} {t : ℝ} {X Y U R Z : Space} {a : Layout X Y K}

theorem denied {W : Finset (Edge d)} (h : negative C K)
    (no : ∀ ω, transcript K ρ C ω → ¬query W ω) : ¬ W ⊆ K := by
  obtain ⟨σ,eq,_⟩ := rank_unique 1 K ρ
  exact no (liftPerm K σ * 1,K) ⟨⟨Finset.Subset.rfl,h⟩,eq⟩

theorem old_value {J : Finset (Edge d)} {y : J → ℝ} (sub : K ⊆ J)
    (stable : restrict sub y = x) (he : e ∈ K) : value y e = value x e := by
  rw [agrees _ (sub he),agrees _ he]
  exact congrFun stable ⟨e,he⟩

theorem Logged.extend {J : Finset (Edge d)} {y : J → ℝ}
    {q : (iid 3 (subtree d n).X).Ω}
    (h : Logged (n:=n) x e j t q) (sub : K ⊆ J) (stable : restrict sub y = x)
    (remain : ¬others e j ⊆ K → ¬others e j ⊆ J) : Logged (n:=n) y e j t q := by
  rcases h with ⟨no,off⟩|⟨yes,f,eq⟩
  · exact .inl ⟨remain no,off⟩
  · exact .inr ⟨yes.trans sub,f,fun i => (old_value sub stable (yes i.property)).trans (eq i)⟩

abbrev young (d n : ℕ) := row (subtree d n) (d-2)

variable (p : Pool a U Z) (s : Focus U (iid 3 (timed (young d n))) R)
    (f : others e j ≃ Fin 3) (z : X.Ω)

theorem log_success (h : Disjoint K (others e j)) :
    Logged (n:=n+1) (((p.extract s f).clocksFrom.grow h).times z) e j t
      (s.get (p.take (a.other z))) := by
  refine .inr ⟨Finset.subset_union_right,f,?_⟩
  intro b
  rw [agrees _ (Finset.subset_union_right b.property)]
  exact p.child_clocks s f h z b

theorem log_failure (absent : ¬others e j ⊆ K)
    (no : z ∉ (p.extract s f).clocksFrom.active t) :
    Logged (n:=n+1) ((p.extract s f).clocksFrom.fail t |>.times z) e j t
      (s.get (p.take (a.other z))) := by
  refine .inl ⟨absent,?_⟩
  intro all
  apply no
  rw [p.hit]
  exact fun i => all i (mem_univ _)

end Response.Cube.Ideal.Clock
