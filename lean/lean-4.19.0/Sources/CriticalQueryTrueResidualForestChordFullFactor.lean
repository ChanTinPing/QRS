module

public import CriticalQueryTrueResidualForestChordAncestorMix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestHomFactorWeight (H : Finset X) (G : SimpleGraph X) :
    (t : ForestShape) → Option X → ForestLabeling X t → ℝ
  | .nil, _, _ => 1
  | .cons c s, p, (x,a,b) => forestRawMarkRow H G c p x *
      forestHomFactorWeight H G c (some x) a * forestHomFactorWeight H G s p b

/-- Full assignment factorization underlying reduction to the marked
Steiner forest. Products are conditional on literal parent labels. -/
theorem forest_hom_factor_exact (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (a : ForestLabeling X t) :
    forestHomFactorWeight H G t p a =
      if a∈forestLabelings H G t p then 1/((forestLabelings H G t p).card:ℝ) else 0 := by
  classical
  induction t generalizing p with
  | nil =>
    cases a
    simp [forestHomFactorWeight,forestLabelings]
  | cons c s hc hs =>
    rcases a with ⟨x,a,b⟩
    rw [forestHomFactorWeight,hc,hs]
    have hmem := forest_labelings_mem_cons H G c s p x a b
    by_cases hx : x∈forestAllowed H G p
    · by_cases ha : a∈forestLabelings H G c (some x)
      · by_cases hb : b∈forestLabelings H G s p
        · have hm := hmem.mpr ⟨hx,ha,hb⟩
          rw [if_pos hm,if_pos ha,if_pos hb]
          unfold forestRawMarkRow
          rw [if_pos hx]
          let C := ((forestLabelings H G c (some x)).card:ℝ)
          let R := ((forestLabelings H G s p).card:ℝ)
          let S : ℝ := ∑ x∈forestAllowed H G p,((forestLabelings H G c (some x)).card:ℝ)
          have htot : ((forestLabelings H G (.cons c s) p).card:ℝ)=S*R := by
            rw [forest_labelings_card_rec,sum_mul,Nat.cast_sum]
            exact sum_congr rfl (fun z _=>Nat.cast_mul _ _)
          have hC' : 0<(forestLabelings H G c (some x)).card := card_pos.mpr ⟨a,ha⟩
          have hR' : 0<(forestLabelings H G s p).card := card_pos.mpr ⟨b,hb⟩
          have hC : 0<C := by dsimp [C]; exact_mod_cast hC'
          have hR : 0<R := by dsimp [R]; exact_mod_cast hR'
          have hS : 0<S := hC.trans_le (single_le_sum (f:=fun z=>((forestLabelings H G c (some z)).card:ℝ)) (fun _ _=>Nat.cast_nonneg _) hx)
          rw [htot]
          change C/S*(1/C)*(1/R)=1/(S*R)
          field_simp [hC.ne',hS.ne',hR.ne']
          ring
        · rw [if_neg (fun h=>hb (hmem.mp h).2.2),if_neg hb]; simp
      · rw [if_neg (fun h=>ha (hmem.mp h).2.1),if_neg ha]; simp
    · rw [if_neg (fun h=>hx (hmem.mp h).1)]; simp [hx,forestRawMarkRow]

end
end JSP960.CriticalQuery.FixedSample

