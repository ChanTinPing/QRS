module

public import Response.Regular.LostDistance
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]

def RowNear (δ : ℝ) (x : C → C → ℝ) := ∀ i, ∃ j, 1-5*δ < x i j

def upperHard (k δ : ℝ) (h : V → Option C) := ∀ i, lineMass k h (some i) ≤ 1+δ

theorem hard_permutation {k δ : ℝ} (hk : 0 ≤ k) (hd : δ ≤ 0.001)
    {h j : V → Option C} (cap : upperHard k δ j)
    (near : RowNear δ (hardOverlap k h j)) :
    ∃ σ : Equiv.Perm C, ∀ i, 1-5*δ < hardOverlap k h j i (σ i) := by
  choose f hf using near
  have inj : Function.Injective f := by
    intro a b e
    by_contra u
    let x := measuredOverlap k (jointMap h j)
    have n (i) : 0 ≤ x i (some (f a)) := by unfold x measuredOverlap; positivity
    have v := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun i => x i (some (f a))) (subset_univ {some a,some b}) (fun i _ _ => n i)
    rw [sum_pair (by simpa using u)] at v
    have w := v.trans (((overlap_margins k h j (some (f a))).2).trans_le (cap (f a)))
    change hardOverlap k h j a (f a)+hardOverlap k h j b (f a) ≤ 1+δ at w
    have r := hf b
    rw [← e] at r
    linarith only [w,r,hf a,hd]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

def NoLargeChanges {S : Type} (G : Net S V) (m : S → Option C) (h : V → Option C)
    (k δ : ℝ) (r : ℕ) :=
  ∀ U, internallySupported G m h U →
    (∀ i, k * (((lostPart h U i).card:ℝ)/Fintype.card V) ≤ 6*δ) → U.card ≤ r

theorem near_distance {S : Type} {G : Net S V} {m n : S → Option C}
    {h j : V → Option C} {k δ : ℝ} {r t : ℕ} (hk : 0 ≤ k) (hd : δ ≤ 0.001)
    (hm : G.Valid m h) (hn : G.Valid n j)
    (ch : upperHard k δ h) (cj : upperHard k δ j)
    (expan : NoLargeChanges G m h k δ r)
    (mass : (hardVertices j).card ≤ (hardVertices h).card + t)
    (near : RowNear δ (hardOverlap k h j)) :
    ∃ σ : Equiv.Perm C, (errors (fun v => (h v).map σ) j).card ≤ 2*r+t := by
  obtain ⟨σ,p⟩ := hard_permutation hk hd cj near
  have small := expan _ (lost_support hm hn σ) (fun i => by
    linarith only [p i,ch i,lost_part_mass k h j σ i])
  exact ⟨σ,by have := lost_distance h j σ; omega⟩

end Response.Regular
