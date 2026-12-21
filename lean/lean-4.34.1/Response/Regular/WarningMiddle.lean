module

public import Response.Regular.TestedFrequency
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V I : Type} [Fintype V] [Fintype I] {k n : ℕ} {δ : ℝ}

def MiddleRestriction (v : I × Bool → V)
    (s : Finset (Messages I k × Messages I k)) (n : ℕ) (δ : ℝ) : Prop :=
  let G := slotNet v
  s = ∅ ∨ ∃ (bad : Finset (I × Bool)) (r b : ℕ) (u : Finset (Messages I k))
      (t : ℝ) (g : Messages I k → V → V) (h : Messages I k → V → Option (Fin k)),
    0 < r ∧ 0 < b ∧ 0 < t ∧ G.locallySparse bad r ∧
    ((bad.card + Fintype.card (I × Bool) / r:ℕ):ℝ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ) ∧
    (∀ m ∈ u, G.Eligible (T := Fin k) t (g m) 0 b m) ∧
    (∀ m ∈ u, G.Valid m (h m) ∧ hardFrequency k δ (h m) ∧ MeanBalance G m n δ t) ∧
    (∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u ∧
      MiddleCase (5*δ) (hardOverlap k (h p.1) (h p.2)))

theorem middle_cover (hd : 0 < δ) {v : I × Bool → V}
    {s : Finset (Messages I k × Messages I k)} (restriction : MiddleRestriction v s n δ) :
    ForestCover v s (middleFamily V k n δ) := by
  rcases restriction with zero|⟨bad,r,b,u,t,g,h,hr,hb,ht,hs,gap,ok,valid,mid⟩
  · exact Or.inl zero
  refine Or.inr ⟨bad,r,b,u,Fin k,V,inferInstance,colourTest,t,g,hr,hb,hs,gap,ok,
    fun p hp => ⟨(mid p hp).1,(mid p hp).2.1⟩,?_,?_,ht⟩
  · intro p hp a x d y
    obtain ⟨l,m,e⟩ := mid p hp
    obtain ⟨g₁,u₁,v₁⟩ := valid p.1 l
    obtain ⟨g₂,u₂,v₂⟩ := valid p.2 m
    exact lifted_middle hd (colours_lift g₁ x) (colours_lift g₂ y)
      u₁ u₂ (tested_frequency v₁ x) (tested_frequency v₂ y) e
  · intro i j c
    unfold colourTest
    split <;> norm_num

theorem warning_middle {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V)
        (s : Equiv.Perm (I × Bool) → Finset (Messages I k × Messages I k)),
        Fintype.card V = N → (∀ x, histogram v x = d) →
        (∀ σ : Equiv.Perm (I × Bool), MiddleRestriction (v ∘ σ) (s σ) n δ) →
        (∑ σ, ((s σ).card:ℝ))/Fintype.card (Equiv.Perm (I × Bool)) ≤
          exp (-(N*(0.02/k))) := by
  filter_upwards [forest_middle hδ hu ht] with k result
  intro d win
  obtain ⟨n,good⟩ := result d win
  refine ⟨n,?_⟩
  filter_upwards [good] with N bound
  intro V I _ _ _ _ v s card reg restriction
  exact bound v s card reg (fun σ => middle_cover hδ (restriction σ))

end Response.Regular
