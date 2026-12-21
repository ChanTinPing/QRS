module

public import CriticalQueryTrueResidualForestPhysicalObstruction
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
universe u
variable {X : Type u} [DecidableEq X] [Fintype X]

def forestInducedCount (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (S : Finset X) : ℝ := by
  classical
  exact (((forestLabelings H G t p).filter (fun a=>¬forestBad G t p S a)).card:ℝ)

omit [Fintype X] in
theorem forest_induced_count_complement (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (S : Finset X) :
    forestBadCount H G t p S + forestInducedCount H G t p S =
      ((forestLabelings H G t p).card:ℝ) := by
  classical
  unfold forestBadCount forestInducedCount
  exact_mod_cast ((card_union_of_disjoint
    (disjoint_filter_filter_neg (forestLabelings H G t p) (forestLabelings H G t p)
      (forestBad G t p S))).symm.trans (congrArg Finset.card
        (filter_union_filter_neg_eq (forestBad G t p S) (forestLabelings H G t p))))

/-- Conditional physical hom-to-induced removal error: each root incurs the
degree obstruction and each child the codegree obstruction, under the
actual predecessor label state. -/
theorem forest_physical_induced_budget (H : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (D Δ B ε η U T : ℝ) (b N : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hε : 0≤ε) (hU : 0≤U)
    (hav : ∑ x ∈ H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hmin : ∀ x ∈ H,D/2≤forestHostDegree H (forestAdjMatrix G) x)
    (hDeg : ∀ x,degreeReal G x≤Δ) (hCodeg : ∀ x z,x≠z → codegreeOff G x z≤B)
    (hERoot : (Δ+1)*(3/(H.card:ℝ))≤ε) (hEChild : (B+1)*(6/D)≤ε)
    (hT : η+(b:ℝ)*U≤T) (hsmall : T+Real.exp T*T^2≤1/2)
    (t : ForestShape) (ht : t.maxWidth≤b) (p : Option X) (S : Finset X)
    (hp : p.elim True (fun x=>x∈H)) (hS : S.card+t.mass≤N) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    (∀ c,c.maxWidth≤b → ∀ x ∈ H,|phi c x-1|≤η) →
    (∀ c,c.maxWidth≤b → ∀ x ∈ H,|forestBranchMessage H w P phi c x|≤U) →
    (1-(t.mass:ℝ)*(N:ℝ)*ε)*((forestLabelings H G t p).card:ℝ) ≤
      forestInducedCount H G t p S ∧
      forestInducedCount H G t p S ≤ ((forestLabelings H G t p).card:ℝ) := by
  classical
  dsimp only
  intro hphi hm
  have hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>(half_pos hD).trans_le (hmin x hx)
  have hFirst : ∀ c s,(ForestShape.cons c s).maxWidth≤b → ∀ p S,
      p.elim True (fun x=>x∈H) → S.card≤N →
      forestFirstBadCount H G c s p S ≤
        (N:ℝ)*ε*((forestLabelings H G (.cons c s) p).card:ℝ) := by
    intro c s hb p S hp hN0
    let Z := forestLabelings H G (.cons c s) p
    have hc : c.maxWidth≤b :=
      ((le_max_left c.maxWidth s.maxWidth).trans (le_max_right _ _)).trans hb
    by_cases hZ : 0<Z.card
    · obtain ⟨law,hlaw⟩ := forest_labeling_atom_of_messages H G D c s p b η U T hD hN hU hT
        hc hav hd hsmall hZ (hphi c hc) hm
      have hh := forest_local_exact_row_obstruction H G D Δ B ε p S law hD hN hp hmin hDeg hCodeg
        hERoot hEChild hε (fun x=>(hlaw x).2.1) (fun x=>(hlaw x).2.2)
      rw [forest_first_bad_event_exact H G c s p S law hZ (fun x=>(hlaw x).1)]
      refine mul_le_mul_of_nonneg_right (hh.trans ?_) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN0) hε
    · have h0 : Z.card=0 := by omega
      have hle : forestFirstBadCount H G c s p S ≤ (Z.card:ℝ) := by
        unfold forestFirstBadCount
        exact_mod_cast (card_filter_le Z (fun a=>forestLocalObstruction G p S (forestLabelRoot a)))
      change _ ≤ (N:ℝ)*ε*(Z.card:ℝ)
      simpa only [h0,Nat.cast_zero,mul_zero] using hle
  have hBad := forest_induced_bad_budget H G b N ε hFirst t ht p S hp hS
  have he := forest_induced_count_complement H G t p S
  constructor
  · nlinarith only [hBad,he]
  · have h0 : 0≤forestBadCount H G t p S := Nat.cast_nonneg _
    linarith only [he,h0]

end
end JSP960.CriticalQuery.FixedSample
