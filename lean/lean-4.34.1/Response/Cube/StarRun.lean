module

public import Response.Cube.PrefixRun
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock
open _root_.Response.Cube.Ideal.Forest

theorem star_runs : StarRuns := by
  intro d hd t ht hi small B large S o I T K Q good pos i ai j aj ne fresh cleanK
  have hu := strict_time hi small
  have six : 6 ≤ B := by exact_mod_cast large
  obtain ⟨sup,eligible,late,ρ,C,rfl,record⟩ := good
  have frame : StarFrame o I i j Q K ρ C :=
    ⟨ai,aj,ne,fresh,eligible,record,late,sup,(transcript_pos_iff ht hu ρ).mp pos⟩
  let n := B+1
  let P := remember ρ n ht hi
  let M := Mode.star o I i j K Q
  let W := roots o i j
  have size : W.card = 2 := roots_card o ne
  let f := Fintype.equivFinOfCardEq (α:=W) (show Fintype.card W = 2 by rw [Fintype.card_coe,size])
  have dis : Disjoint K W := (root_fresh ai aj cleanK).symm
  let a := previous dis f n
  have initial : (K ∪ W).card ≤ K.card + 2 := by
    exact (card_union_le _ _).trans (by omega)
  have bound : (K ∪ W).card ≤ K.card+B := by omega
  refine ⟨P,?_⟩
  apply launch_pair frame cleanK f (remember_start ρ n ht hi)
  intro σ ok valid openRows D state
  let s : Station M P.X t B :=
    ⟨K ∪ W,σ,C,valid,subset_union_left,subset_union_right,bound,_,a,D,state⟩
  have live : s.ideal ⊆ (P.start ht hi).set := by
    have eq : (P.start ht hi).set = a.condition (refinement subset_union_left ρ t) :=
      (remember_start ρ n ht hi).trans (previous_live dis f ρ t)
    change D.set ⊆ _
    rw [state,eq]
    intro z hz
    exact ⟨⟨hz.1.1,(extends_iff subset_union_left hz.1.2).mp ok⟩,hz.2⟩
  apply Chart.seed_pair (P:=P) (s:=s) hd ht hu le_rfl size initial
    (root_block o I ne) openRows live f
  · intro z e
    rw [agrees _ (s.known e.property)]
    exact congrFun (Clock.right dis z.1 ((double d n f).times z.2)) e
  · exact ⟨_,Pool.full (a:=a) rfl,fun _ => rfl⟩

/-- Two-sided Johnson–Pinto scale for the uniform-order greedy process. -/
theorem johnson_pinto : JohnsonPinto :=
  from_executions prefix_runs star_runs

end Response.Cube
