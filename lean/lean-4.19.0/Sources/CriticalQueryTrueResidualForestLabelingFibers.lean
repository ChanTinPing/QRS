module

public import CriticalQueryTrueResidualForestLabelings
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

def forestLabelRoot {c s : ForestShape} (a : ForestLabeling X (.cons c s)) : X :=
  (show X × ForestLabeling X c × ForestLabeling X s from a).1

omit [DecidableEq X] in

theorem forest_labelings_mem_cons (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (x : X) (a : ForestLabeling X c) (b : ForestLabeling X s) :
    ((x,a,b) : ForestLabeling X (.cons c s)) ∈ forestLabelings H G (.cons c s) p ↔
      x ∈ forestAllowed H G p ∧ a ∈ forestLabelings H G c (some x) ∧ b ∈ forestLabelings H G s p := by
  classical
  let : DecidableEq (X × ForestLabeling X c × ForestLabeling X s) :=
    fun u v => Classical.propDecidable (u = v)
  rw [forestLabelings]
  constructor
  · intro hx
    obtain ⟨y,hy,hm⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨⟨a',b'⟩,hab,he⟩ := Finset.mem_map.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change (y,a',b')=(x,a,b) at he
    cases he
    exact ⟨hy,ha,hb⟩
  · rintro ⟨hx,ha,hb⟩
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_map.mpr
      ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

theorem forest_labelings_root_fiber_card (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (x : X) :
    ((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x)).card =
      if x∈forestAllowed H G p then
        (forestLabelings H G c (some x)).card*(forestLabelings H G s p).card else 0 := by
  classical
  split_ifs with hx
  · let inj : (ForestLabeling X c × ForestLabeling X s) ↪ ForestLabeling X (.cons c s) :=
      ⟨fun a=>(x,a),fun _ _ h=>congrArg Prod.snd h⟩
    have hE : (forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x) =
        ((forestLabelings H G c (some x)).product (forestLabelings H G s p)).map inj := by
      ext y
      rw [mem_filter,mem_map]
      rcases y with ⟨y,a,b⟩
      constructor
      · rintro ⟨hL,hr⟩
        have hh : y=x := hr
        subst y
        obtain ⟨hy,ha,hb⟩ := (forest_labelings_mem_cons H G c s p x a b).mp hL
        exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
      · rintro ⟨⟨a',b'⟩,hab,he⟩
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        change (x,a',b')=(y,a,b) at he
        cases he
        exact ⟨(forest_labelings_mem_cons H G c s p x a b).mpr ⟨hx,ha,hb⟩,rfl⟩
    rw [hE,card_map]
    exact Finset.card_product _ _
  · have hE : (forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨y,a,b⟩ hy
      obtain ⟨h,he⟩ := mem_filter.mp hy
      have H := (forest_labelings_mem_cons H G c s p y a b).mp h
      have he' : y=x := he
      exact hx (he' ▸ H.1)
    rw [hE,card_empty]

/-- Under uniform allowed hom maps, the first child/root position is drawn
by actual branch mass, with the unchosen sibling's count cancelling exactly. -/
theorem forest_labelings_root_fiber_probability (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) (x : X)
    (hS : 0<(forestLabelings H G (.cons c s) p).card) :
    (((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x)).card:ℝ) /
      ((forestLabelings H G (.cons c s) p).card:ℝ) =
      if x∈forestAllowed H G p then
        forestHostHom H (forestAdjMatrix G) c x /
          (∑ y ∈ forestAllowed H G p,forestHostHom H (forestAdjMatrix G) c y) else 0 := by
  classical
  have hS' : 0<((forestLabelings H G (.cons c s) p).card:ℝ) := by exact_mod_cast hS
  have he : ((forestLabelings H G (.cons c s) p).card:ℝ) =
      (∑ y ∈ forestAllowed H G p,forestHostHom H (forestAdjMatrix G) c y) *
        ((forestLabelings H G s p).card:ℝ) := by
    rw [forest_labelings_card_rec]
    simp only [Nat.cast_sum,Nat.cast_mul,forest_labelings_card_eq_host,Finset.sum_mul]
  have hn : ((forestLabelings H G s p).card:ℝ)≠0 := by intro Hz; simp [he,Hz] at hS'
  rw [forest_labelings_root_fiber_card]
  split_ifs with hx
  · simp only [Nat.cast_mul,forest_labelings_card_eq_host,he]
    exact mul_div_mul_right _ _ hn
  · simp

end
end JSP960.CriticalQuery.FixedSample
