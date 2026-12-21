module

public import Response.Regular.SplitPairs
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V I : Type} [Fintype V] [Fintype I] {k n : ℕ} {δ ρ : ℝ}

/-- Deterministic restrictions on each retained family. All cutoffs may
depend on its realization. No estimate of the number of pairs is assumed. -/
def Pruned (v : I × Bool → V) (u : Finset (Messages I k)) (H : CentresMap I V k)
    (n : ℕ) (δ ρ : ℝ) : Prop :=
  let G := slotNet v
  u = ∅ ∨ ∃ (bad : Finset (I × Bool)) (l b r a : ℕ)
    (t : ℝ) (g : Messages I k → V → V),
    0 < l ∧ 0 < b ∧ 0 < t ∧ G.locallySparse bad l ∧
    ((bad.card + Fintype.card (I × Bool) / l:ℕ):ℝ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ) ∧
    ((bad.card + Fintype.card (I × Bool) / l:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    ((2*r+a:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    (∀ m ∈ u, G.Eligible (T := Fin k) t (g m) 0 b m) ∧
    (∀ m ∈ u, G.Valid m (H m) ∧ hardFrequency k δ (H m) ∧ MeanBalance G m n δ t) ∧
    (∀ m ∈ u, upperHard k δ (H m)) ∧
    (∀ m ∈ u, NoLargeChanges G m (H m) k δ r) ∧
    (∀ m ∈ u, ∀ o ∈ u, (hardVertices (H o)).card ≤ (hardVertices (H m)).card + a)

theorem pruned_middle {v : I × Bool → V} {u : Finset (Messages I k)} {H : CentresMap I V k}
    (h : Pruned v u H n δ ρ) : MiddleRestriction v (middlePairs u H δ) n δ := by
  rcases h with z|⟨bad,l,b,r,a,t,g,hl,hb,ht,sparse,isol,_,_,el,val,_⟩
  · exact Or.inl (by simp [middlePairs,z])
  refine Or.inr ⟨bad,l,b,u,t,g,H,hl,hb,ht,sparse,isol,el,val,?_⟩
  intro p hp
  obtain ⟨m,e⟩ := mem_filter.mp hp
  exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,e⟩

theorem pruned_near (k : ℕ) {ε : ℝ} (he : 0 < ε) (hd : δ ≤ 0.001) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
        (v : I × Bool → V) (u : Finset (Messages I k)) (H : CentresMap I V k) (n : ℕ),
        Fintype.card V = N → Pruned v u H n δ ρ →
        ((nearPairs u H δ).card:ℝ) ≤ u.card * exp (ε*N) := by
  obtain ⟨ρ,hp,good⟩ := uniform_near (Fin k) he
  refine ⟨ρ,hp,?_⟩
  filter_upwards [good] with N w
  intro V I _ _ _ v u H n card h
  subst N
  rcases h with z|⟨bad,l,b,r,a,t,g,hl,_,_,sparse,_,bit,rad,_,val,upp,gap,diff⟩
  · simp [nearPairs,z]
  have su (p) (hp : p ∈ nearPairs u H δ) := mem_product.mp (mem_filter.mp hp).1
  refine w (slotNet v) rfl hl sparse hd rad bit u _ H
    (fun m mh => (val m mh).1) ?_ ?_ su ?_ ?_
  · simpa only [Fintype.card_fin] using upp
  · simpa only [Fintype.card_fin] using gap
  · exact fun p h => diff _ (su p h).1 _ (su p h).2
  · intro p h
    rw [Fintype.card_fin]
    exact (mem_filter.mp h).2

end Response.Regular
