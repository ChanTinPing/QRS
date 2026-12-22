module

public import CriticalQueryTrueResidualForestPositionsExact
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

omit [DecidableEq X] in
theorem forest_labelings_nonempty (H : Finset X) (G : SimpleGraph X)
    (hH : H.Nonempty) (hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x)
    (t : ForestShape) (p : Option X) (hp : p.elim True (fun x=>x∈H)) :
    (forestLabelings H G t p).Nonempty := by
  classical
  induction t generalizing p with
  | nil => exact ⟨PUnit.unit,Finset.mem_singleton_self _⟩
  | cons c s hc hs =>
    have hA : (forestAllowed H G p).Nonempty := by
      cases p with
      | none =>
        obtain ⟨x,hx⟩ := hH
        exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
      | some x =>
        apply card_pos.mp
        have h := forest_allowed_some_card H G x
        have hh : 0<((forestAllowed H G (some x)).card:ℝ) := by rw [h]; exact hd x hp
        exact_mod_cast hh
    obtain ⟨x,hx⟩ := hA
    have hxH : x∈H := (mem_filter.mp hx).1
    obtain ⟨a,ha⟩ := hc (some x) hxH
    obtain ⟨d,hd⟩ := hs p hp
    exact ⟨(x,a,d),(forest_labelings_mem_cons H G c s p x a d).mpr ⟨hx,ha,hd⟩⟩

/-- Converting the literal hom-to-induced retained mass into an additive
log-rate loss without silently taking logs of zero. -/
theorem forest_induced_log_relative (x Z g ε : ℝ) (hZ : 0<Z) (hg : 0<g)
    (hε : ε≤1/2) (hlo : (1-ε)*Z≤x) (hhi : x≤Z) :
    |Real.log (x/g)|≤|Real.log (Z/g)|+2*ε := by
  have hx : 0<x := (mul_pos (by linarith) hZ).trans_le hlo
  have hratio : 1-ε≤x/Z := (le_div_iff₀ hZ).mpr hlo
  have hratio' : x/Z≤1 := (div_le_iff₀ hZ).mpr (by simpa using hhi)
  have hb : |Real.log (x/Z)|≤2*ε := (forest_log_near_one (x/Z) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith : x/Z-1≤0)]; linarith) (by norm_num : (0:ℝ)≤2))
  have he : Real.log (x/g) = Real.log (Z/g)+Real.log (x/Z) := by
    rw [Real.log_div hx.ne' hg.ne',Real.log_div hZ.ne' hg.ne',Real.log_div hx.ne' hZ.ne']
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right hb _)

omit [DecidableEq X] in
theorem forest_tree_card_total_hom (H : Finset X) (G : SimpleGraph X) (c : ForestShape) :
    ((forestLabelings H G (.cons c .nil) none).card:ℝ) =
      ∑ x ∈ H,forestHostHom H (forestAdjMatrix G) c x := by
  rw [forest_labelings_card_no_parent]
  have h : (forestLabelings H G .nil none).card = 1 := Finset.card_singleton _
  rw [h,Nat.cast_one,mul_one]

theorem forest_tree_induced_log (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (D q ε : ℝ)
    (hN : 0<(H.card:ℝ)) (hD : 0<D)
    (hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hε : ε≤1/2)
    (hhom : |Real.log ((∑ x ∈ H,forestHostHom H (forestAdjMatrix G) c x) /
        ((H.card:ℝ)*D^c.mass))|≤q)
    (hind : (1-ε)*((forestLabelings H G (.cons c .nil) none).card:ℝ) ≤
        forestInducedCount H G (.cons c .nil) none ∅ ∧
      forestInducedCount H G (.cons c .nil) none ∅ ≤
        ((forestLabelings H G (.cons c .nil) none).card:ℝ)) :
    |Real.log (forestInducedCount H G (.cons c .nil) none ∅/((H.card:ℝ)*D^c.mass))|≤q+2*ε := by
  have hN' : H.Nonempty := by apply card_pos.mp; exact_mod_cast hN
  have hZ := forest_labelings_nonempty H G hN' hd (.cons c .nil) none trivial
  have hZ' : 0<((forestLabelings H G (.cons c .nil) none).card:ℝ) := by exact_mod_cast card_pos.mpr hZ
  refine (forest_induced_log_relative _ _ _ ε hZ' (by positivity) hε hind.1 hind.2).trans ?_
  exact add_le_add_left (by rw [forest_tree_card_total_hom]; exact hhom) _

end
end JSP960.CriticalQuery.FixedSample
