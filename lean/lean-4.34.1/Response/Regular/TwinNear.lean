module

public import Response.Regular.TwinCut
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

theorem near_bound (k : ℕ) {ε δ : ℝ} (he : 0 < ε) (hd : δ ≤ 0.001) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
        {n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p} (P : StarProfile V E g η)
        (G : Graph V n) (u : Finset (Msg V k n)) (j : ℕ),
        G.src = Prod.fst → Fintype.card V = N → Limits k n p δ → exp η-1 ≤ δ/2 →
        Cut P G u j δ ρ → ((near G u δ).card:ℝ) ≤ u.card * exp (ε*N) := by
  obtain ⟨ρ,hp,good⟩ := uniform_near (Fin k) he
  refine ⟨ρ,hp,?_⟩
  filter_upwards [good,eventually_gt_atTop (0:ℕ)] with N w pos
  intro V E _ _ _ n p η g P G u j src card win small h
  subst N
  rcases h with z|⟨bad,l,b,r,t,B,hl,_,_,sparse,_,bit,rad,_,ok,typ,gap⟩
  · simp [near,z]
  have su (q) (hq : q ∈ near G u δ) := mem_product.mp (mem_filter.mp hq).1
  refine w G (r:=r) (a:=0) rfl hl sparse hd (by simpa only [add_zero] using rad)
    bit u _ (hard G) (fun m mh => valid src (ok m mh)) ?_ ?_ su ?_ ?_
  · rw [Fintype.card_fin]
    exact fun m hm => (centre_bounds P (typ m hm) pos win hd small).2.1
  · simpa only [Fintype.card_fin] using gap
  · intro q hq
    rw [add_zero]
    exact (hard_equal_size P (typ _ (su q hq).2) (typ _ (su q hq).1)).le
  · intro q hq
    rw [Fintype.card_fin]
    exact (mem_filter.mp hq).2

end Response.Regular.Twin
