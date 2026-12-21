module

public import Response.SATGraph.SideHoles
public import Response.SATGraph.Completion
@[expose] public section

/-!
# From hidden pairings to the ordinary open graph

An observer sees just the set of edges from the left to the right. The
decoder reads this set, never the hidden symbols. For a truncated request
histogram the decoder may fall back to any ordinary graph; the price
of this exception will be bounded separately.
-/

open scoped Classical
open Finset Fintype Sum Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {I : Type} [Fintype I] {h : ℕ}

def exhibit (G : OpenGraph I h) : Set ((I ⊕ I) × (I ⊕ I)) :=
  Set.range fun i : Used G.1 => (inl i.val,inr (G.2 i))

theorem exhibit_inj : Function.Injective (exhibit (I:=I) (h:=h)) := by
  rintro ⟨D,F⟩ ⟨C,E⟩ eq
  have hdc : D = C := by
    apply Subtype.ext
    ext i
    apply not_iff_not.mp
    constructor
    · intro hi
      have hp : (inl i,inr (F ⟨i,hi⟩)) ∈ exhibit (I:=I) ⟨D,F⟩ := ⟨⟨i,hi⟩,rfl⟩
      rw [eq] at hp
      obtain ⟨j,hj⟩ := hp
      have ha : j.val = i := inl.inj (congrArg Prod.fst hj)
      exact ha ▸ j.property
    · intro hi
      have hp : (inl i,inr (E ⟨i,hi⟩)) ∈ exhibit (I:=I) ⟨C,E⟩ := ⟨⟨i,hi⟩,rfl⟩
      rw [← eq] at hp
      obtain ⟨j,hj⟩ := hp
      have ha : j.val = i := inl.inj (congrArg Prod.fst hj)
      exact ha ▸ j.property
  subst C
  congr 1
  ext i
  have hp : (inl i.val,inr (F i)) ∈ exhibit (I:=I) ⟨D,F⟩ := ⟨i,rfl⟩
  rw [eq] at hp
  obtain ⟨j,hj⟩ := hp
  have ha : j = i := Subtype.ext (inl.inj (congrArg Prod.fst hj))
  subst j
  exact (inr.inj (congrArg Prod.snd hj)).symm

def interpret (h : ℕ) [Nonempty (OpenGraph I h)] :=
  Function.invFun (exhibit (I:=I) (h:=h))

theorem interpret_eq [Nonempty (OpenGraph I h)] (G : OpenGraph I h) :
    interpret h (exhibit G) = G := Function.leftInverse_invFun exhibit_inj G

namespace Bipartite
open Pairing
variable {A J : Type} (l r : I → A) (P : Pairing flip (col l r))

def voids := univ.filter (fun i : I => P.Hole (inl i))

theorem voids_card : (voids l r P).card = Fintype.card (Open P.adj false) := by
  let e : {i // i ∈ voids l r P} → Open P.adj false :=
    fun i => ⟨inl i.val,rfl,(mem_filter.mp i.property).2⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      exact Subtype.ext (inl.inj (congrArg Subtype.val h))
    · rintro ⟨i|j,hi,hx⟩
      · exact ⟨⟨i,mem_filter.mpr ⟨mem_univ i,hx⟩⟩,rfl⟩
      · cases hi
  rw [← Fintype.card_congr (Equiv.ofBijective e he),Fintype.card_coe]

theorem right_end {i : I} (hi : i ∉ voids l r P) :
    ∃ j : I, P.adj (inl i) (inr j) := by
  by_contra! he
  apply hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro (j|j) a
  · have h := congrArg Prod.fst (P.typed a)
    cases h
  · exact he j a

theorem show_open (hc : Fintype.card (Open P.adj false) = h) :
    ∃ G : OpenGraph I h, exhibit G = visible l r P := by
  let D : Gaps I h := ⟨voids l r P,(voids_card l r P).trans hc⟩
  choose g hg using (fun i : Used D => right_end l r P i.property)
  have hin : Function.Injective g := by
    intro i j he
    have ha := hg i
    rw [he] at ha
    exact Subtype.ext (inl.inj (P.unique (P.symm ha) (P.symm (hg j))))
  refine ⟨⟨D,g,hin⟩,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨hg i,rfl⟩
  · rcases z with ⟨i|i,y⟩
    · rintro ⟨a,_⟩
      have hi : i ∉ voids l r P := fun e => (mem_filter.mp e).2 y a
      exact ⟨⟨i,hi⟩,Prod.ext rfl (P.unique (hg ⟨i,hi⟩) a)⟩
    · rintro ⟨_,e⟩
      cases e

theorem fitted [Fintype A] [Fintype J] [Nonempty (OpenGraph I h)]
    (u : J → A) (hP : P.stock = tally l r (pile u))
    (hu : ∀ a, pile u a ≤ cap l r a) (hi : Fintype.card I = Fintype.card J + h) :
    exhibit (interpret h (visible l r P)) = visible l r P := by
  obtain ⟨G,e⟩ := show_open l r P (open_size l r u P hP hu hi hi false)
  rw [← e,interpret_eq]

end Bipartite
end Response.SATGraph
