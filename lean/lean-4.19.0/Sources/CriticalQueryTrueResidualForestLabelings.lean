module

public import CriticalQueryTrueResidualForestPhysicalRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u}

/-- Literal labels in preorder: a root, its child forest, then its siblings. -/
def ForestLabeling (X : Type u) : ForestShape→Type u
  | .nil => PUnit
  | .cons c s => X × ForestLabeling X c × ForestLabeling X s

def forestAllowed (H : Finset X) (G : SimpleGraph X) (p : Option X) : Finset X := by
  classical
  exact H.filter (fun x=>p.elim True (fun y=>G.Adj y x))

def forestLabelings (H : Finset X) (G : SimpleGraph X) :
    (t : ForestShape) → Option X → Finset (ForestLabeling X t)
  | .nil, _ => by
    classical
    exact {PUnit.unit}
  | .cons c s, p => by
    classical
    exact (forestAllowed H G p).biUnion fun x=>
      ((forestLabelings H G c (some x)).product (forestLabelings H G s p)).map
        (⟨fun a=>(x,a),fun _ _ h=>congrArg Prod.snd h⟩ : _ ↪ ForestLabeling X (.cons c s))

/-- Exact branch partition: no independence assumption about distinct vertex
labels is used, since repetitions remain allowed at this stage. -/
theorem forest_labelings_card_rec (H : Finset X) (G : SimpleGraph X) (c s : ForestShape) (p : Option X) :
    (forestLabelings H G (.cons c s) p).card =
      ∑ x ∈ forestAllowed H G p, (forestLabelings H G c (some x)).card*(forestLabelings H G s p).card := by
  classical
  simp only [forestLabelings]
  rw [card_biUnion]
  · simp only [card_map]
    exact sum_congr rfl (fun x hx=>Finset.card_product _ _)
  · intro a ha b hb hab
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z hza hzb
    obtain ⟨u,hu,hea⟩ := mem_map.mp hza
    obtain ⟨v,hv,heb⟩ := mem_map.mp hzb
    exact hab (congrArg (fun z : ForestLabeling X (.cons c s)=>z.1) (hea.trans heb.symm))

def forestAdjMatrix (G : SimpleGraph X) (x y : X) : ℝ := by
  classical
  exact if G.Adj x y then 1 else 0

theorem forest_labelings_card_eq_host (H : Finset X) (G : SimpleGraph X) (t : ForestShape) (x : X) :
    ((forestLabelings H G t (some x)).card:ℝ)=forestHostHom H (forestAdjMatrix G) t x := by
  classical
  induction t generalizing x with
  | nil =>
    simp [forestLabelings,forestHostHom]
    exact Finset.card_singleton _
  | cons c s hc hs =>
    rw [forest_labelings_card_rec]
    simp only [Nat.cast_sum,Nat.cast_mul,hc,hs,forestHostHom,←sum_mul]
    unfold forestAllowed forestAdjMatrix
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;> simp [h]

theorem forest_labelings_card_no_parent (H : Finset X) (G : SimpleGraph X) (c s : ForestShape) :
    ((forestLabelings H G (.cons c s) none).card:ℝ)=
      (∑ x ∈ H,forestHostHom H (forestAdjMatrix G) c x)*((forestLabelings H G s none).card:ℝ) := by
  classical
  have h : forestAllowed H G none = H := by
    ext x
    unfold forestAllowed
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hx => ⟨hx, trivial⟩⟩
  rw [forest_labelings_card_rec, h]
  simp [Nat.cast_sum,Nat.cast_mul,forest_labelings_card_eq_host,sum_mul]

end
end JSP960.CriticalQuery.FixedSample
