module

public import CriticalQueryTrueResidualForestNonedges
public import CriticalQueryReferenceERTriangleGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A homogeneous message normalizes on the real allowed row without
assuming that its conditional child law is itself uniform. -/
def normalizedForestRow (U : Finset V) (w : V→ℝ)
    (h : ∀ x∈U,0≤w x) (hz : 0<∑ x∈U,w x) : FiniteLaw V where
  mass x := if x∈U then w x/(∑ y∈U,w y) else 0
  nonneg x := by
    split
    next hx => exact div_nonneg (h x hx) hz.le
    next _ => exact le_rfl
  total := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_div,div_self hz.ne']

theorem normalizedForestRow_atom (U : Finset V) (w : V→ℝ)
    (a b : ℝ) (ha : 0<a) (hU : U.Nonempty) (hw : ∀ x∈U,a≤w x∧w x≤b) :
    let p := normalizedForestRow U w (fun x hx=>ha.le.trans (hw x hx).1)
      (by
        have hb : (U.card:ℝ)*a≤∑ x∈U,w x := by
          rw [←nsmul_eq_mul,←sum_const]
          exact sum_le_sum (fun x hx=>(hw x hx).1)
        exact (mul_pos (by exact_mod_cast card_pos.mpr hU) ha).trans_le hb)
    ∀ x∈U,p.mass x≤b/(a*(U.card:ℝ)) := by
  dsimp only
  intro x hx
  simp only [normalizedForestRow,ite_eq_left hx]
  have hB : 0≤b := ha.le.trans ((hw x hx).1.trans (hw x hx).2)
  have hn : 0<(U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  have hd : a*(U.card:ℝ)≤∑ y∈U,w y := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun x hx=>(hw x hx).1)
  exact (div_le_div_of_nonneg_right (hw x hx).2 ((mul_pos ha hn).le.trans hd)).trans
    (div_le_div_of_nonneg_left hB (mul_pos ha hn) hd)

theorem forest_root_row_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : FiniteLaw V) (S : Finset V) (r Δ : ℝ) (hr : 0≤r)
    (hDom : ∀ x,p.mass x≤r) (hΔ : ∀ z∈S,degreeReal G z≤Δ) :
    eventProb p (fun x=>∃ z∈S,x=z∨G.Adj z x)≤(S.card:ℝ)*(Δ+1)*r := by
  refine (eventProb_union_le p S (fun z x=>x=z∨G.Adj z x)).trans ?_
  apply le_trans (sum_le_sum (fun z hz=>forest_new_root_one_old_obstruction G p z r Δ hr hDom (hΔ z hz)))
  rw [sum_const,nsmul_eq_mul]
  ring_nf
  exact le_rfl

theorem forest_child_row_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : FiniteLaw V) (x : V) (S : Finset V) (hx : x∉S) (r B : ℝ) (hr : 0≤r)
    (hDom : ∀ y,G.Adj x y→p.mass y≤r)
    (hSupport : ∀ y,¬G.Adj x y→p.mass y=0)
    (hB : ∀ z∈S,codegreeOff G x z≤B) :
    eventProb p (fun y=>∃ z∈S,y=z∨G.Adj z y)≤(S.card:ℝ)*(B+1)*r := by
  refine (eventProb_union_le p S (fun z y=>y=z∨G.Adj z y)).trans ?_
  apply le_trans (sum_le_sum (fun z hz=>forest_child_one_old_obstruction G p x z
      (fun H=>hx (H ▸ hz)) r B hr hDom hSupport (hB z hz)))
  rw [sum_const,nsmul_eq_mul]
  ring_nf
  exact le_rfl

end
end JSP960.CriticalQuery.FixedSample
