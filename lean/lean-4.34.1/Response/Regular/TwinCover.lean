module

public import Response.Regular.TwinSites
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n j : ℕ} {p η δ ρ : ℝ} {g : FixedInput (Fin k) n p}

set_option maxHeartbeats 600000 in
theorem cover (P : StarProfile V E g η) (N : 0 < Fintype.card V)
    (win : Limits k n p δ) (hd : 0 < δ) (hu : δ ≤ 0.001) (small : exp η-1 ≤ δ/2)
    (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (u : Finset (Msg V k n))
    (h : Cut P (groupedNet φ σ) u j δ ρ) :
    ((middle (groupedNet φ σ) u δ).card:ℝ) ≤
      exp (-(Fintype.card V*(0.64/k))) *
      ∑ a ∈ middleFamily V k j δ, budget clash 0 (a ∘ (sites φ ∘ σ)) := by
  let G := groupedNet φ σ
  let w := middleFamily V k j δ
  have kk := g.many
  rw [Fintype.card_fin] at kk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_pair_bound (sites φ ∘ σ) w)
    (exp_pos _).le)
  rcases h with z|⟨bad,l,b,r,t,B,hl,hb,ht,sparse,gap,_,_,tol,ok,typ,_⟩
  · rw [z,show middle (groupedNet φ σ) ∅ δ = (∅ : Finset (Msg V k n × Msg V k n)) by
      simp [middle],card_empty,Nat.cast_zero]; positivity
  have su (a) (ha : a ∈ middle G u δ) := mem_product.mp (mem_filter.mp ha).1
  refine bit_saving (Nat.cast_nonneg _) (by omega : 0 < k) ?_ gap
  refine pairs G colourTest t hl hb sparse (turns φ σ) u _ _ B ok su ?_ ?_ ht
  · intro a ha f hf d hy
    have lift {m : Msg V k n} (hm : m ∈ u) {c : V → Fin k}
        (hc : c ∈ colours G colourTest (2*t) m) : liftsHard (hard G m) c := by
      intro v i hi
      exact (((valid rfl (ok _ hm)).centre v i).mp hi _).mp ((admissible hc).1 v)
    obtain ⟨x,y⟩ := su a ha
    refine proper_pair_mem (sites φ ∘ σ) w f d ?_
      (transfers φ σ (proper G _ _ (ok _ x) hf)) (transfers φ σ (proper G _ _ (ok _ y) hy))
    exact lifted_middle hd (lift x hf) (lift y hy)
      (centre_bounds P (typ _ x) N win hu small).1 (centre_bounds P (typ _ y) N win hu small).1
      (frequency P rfl (typ _ x) N tol hf) (frequency P rfl (typ _ y) N tol hy)
      (mem_filter.mp ha).2
  · intro i v c
    unfold colourTest
    split <;> norm_num

end Response.Regular.Twin
