module

public import Response.Cube.SeedOne
public import Response.Cube.SeedPair
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock
open _root_.Response.Cube.Ideal.Forest

theorem strict_time {t : ℝ} (hi : t ≤ 1) (small : t^3 ≤ 1/2) : t < 1 := by
  apply lt_of_le_of_ne hi
  rintro rfl
  norm_num at small

theorem prefix_runs : PrefixRuns := by
  intro d hd t ht hi small B large W lo two S
  have hu := strict_time hi small
  have six : 6 ≤ B := by exact_mod_cast large
  let n := B+1
  let P := plain d n
  let M := Mode.early W
  have bound : W.card ≤ M.base.card+B := by omega
  have valid (ρ : Ranking W) : M.frame W ρ ∅ :=
    ⟨by simp [negative],by simp [rowOnly]⟩
  have inside : ∀ e ∈ M.group, M.inside e := fun _ _ => trivial
  refine ⟨P,?_⟩
  rcases show W.card = 1 ∨ W.card = 2 by omega with size|size
  · let f := Fintype.equivFinOfCardEq (α:=W) (show Fintype.card W = 1 by rw [Fintype.card_coe,size])
    let a := single d n f t
    have eq : (P.start ht hi).set = a.condition (activeAll W t) :=
      (plain_start ht hi).trans (single_live f t)
    rw [size]
    apply launch a eq
    intro ρ D state
    let s : Station M P.X t B :=
      ⟨W,ρ,∅,valid ρ,empty_subset _,Subset.rfl,bound,_,a,D,state⟩
    have live : s.ideal ⊆ (P.start ht hi).set := by
      change D.set ⊆ _
      rw [state,eq]
      exact fun _ h => ⟨h.1.1,h.2⟩
    apply Chart.seed_one (P:=P) (s:=s) hd ht hu le_rfl size (show W.card ≤ _ by omega)
      inside (early_pending W two) live f
    · intro z e
      rw [agrees _ (show e.val ∈ s.K from e.property)]
      rfl
    · exact ⟨_,Pool.split (a:=a) (active d n t) (Projection.active_meas d n t) rfl,fun _ => rfl⟩
  · let f := Fintype.equivFinOfCardEq (α:=W) (show Fintype.card W = 2 by rw [Fintype.card_coe,size])
    let a := double d n f
    have eq : (P.start ht hi).set = a.condition (activeAll W t) :=
      (plain_start ht hi).trans (double_live f t)
    rw [size]
    apply launch a eq
    intro ρ D state
    let s : Station M P.X t B :=
      ⟨W,ρ,∅,valid ρ,empty_subset _,Subset.rfl,bound,_,a,D,state⟩
    have live : s.ideal ⊆ (P.start ht hi).set := by
      change D.set ⊆ _
      rw [state,eq]
      exact fun _ h => ⟨h.1.1,h.2⟩
    apply Chart.seed_pair (P:=P) (s:=s) hd ht hu le_rfl size (show W.card ≤ _ by omega)
      inside (early_pending W two) live f
    · intro z e
      rw [agrees _ (show e.val ∈ s.K from e.property)]
      rfl
    · exact ⟨_,Pool.full (a:=a) rfl,fun _ => rfl⟩

end Response.Cube
