module

public import Response.Zigzag.Palm
public import Response.Zigzag.Joint
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n : ℕ} {I : Type} [Fintype I]
def cleared (E : ER.Edges n) (G : Graph n) : Graph n :=
  ⟨G.val \ E,mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp G.property))⟩

theorem cleared_sum (E : ER.Edges n) (h : E ⊆ ER.pairs n) (f : Graph n → ℝ) :
    ∑ G, f (cleared E G) = 2^E.card *
      ∑ G : Graph n, if Disjoint G.val E then f G else 0 := by
  let p (H : ER.Edges n) := if h : H ∈ (ER.pairs n).powerset then f ⟨H,h⟩ else 0
  have he := density p h
  rw [← graph_sum,← graph_sum] at he
  have ha (G : Graph n) : p G.val = f G := by unfold p; rw [dite_eq_left G.property]
  have hb (G : Graph n) : p (G.val \ E) = f (cleared E G) := ha (cleared E G)
  simp only [hb,ha] at he
  exact he

def family (E : I → ER.Edges n) (h : ∀ i, E i ⊆ ER.pairs n) : Palm I (Graph n) where
  live G := univ.filter fun i => Disjoint G.val (E i)
  force i G := cleared (E i) G
  p i := ((2:ℝ)^(E i).card)⁻¹
  range i := ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  increasing i G := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono_left sdiff_subset⟩
  law i f := by
    rw [cleared_sum (E i) (h i),inv_mul_cancel_left₀ (by positivity)]
    simp

theorem shared {E : I → ER.Edges n} {h : ∀ i, E i ⊆ ER.pairs n}
    {i j : I} (he : (family E h).adj i j) : (E i ∩ E j).Nonempty := by
  obtain ⟨G,hg⟩ := he
  simp only [Palm.moves,family,mem_filter,mem_univ,true_and,cleared] at hg
  obtain ⟨e,he,hj⟩ := not_disjoint_iff.mp hg.2
  exact ⟨e,mem_inter.mpr ⟨by
    by_contra hn
    exact disjoint_left.mp hg.1 (mem_sdiff.mpr ⟨he,hn⟩) hj,hj⟩⟩
end Response.Zigzag
