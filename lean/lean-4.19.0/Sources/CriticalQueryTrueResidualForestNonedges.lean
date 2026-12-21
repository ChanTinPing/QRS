module

public import CriticalQueryTrueResidualForestEmbedding
public import CriticalQueryCodegreeCentering
public import CriticalQueryReferenceVetoDependency
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem finite_forbidden_mass_le (p : FiniteLaw V) (S : Finset V) (r : ℝ)
    (h : ∀ x∈S,p.mass x≤r) :
    eventProb p (fun x=>x∈S)≤(S.card:ℝ)*r := by
  classical
  have hEq : eventProb p (fun x=>x∈S)=∑ x∈S,p.mass x := by
    calc
      _ = ∑ x∈univ.filter (fun x=>x∈S),p.mass x := by
        rw [eventProb,sum_filter]
        exact sum_congr rfl (fun x _=>by by_cases H:x∈S <;> simp [H])
      _ = _ := by rw [filter_mem_eq_inter,univ_inter]
  rw [hEq]
  exact (sum_le_sum (fun x hx=>h x hx)).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- One old label forbids itself and its at most Δ neighbors when
the next location is the root of a new tree. -/
theorem forest_new_root_one_old_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : FiniteLaw V) (z : V) (r Δ : ℝ) (hr : 0≤r)
    (hDom : ∀ x,p.mass x≤r) (hΔ : degreeReal G z≤Δ) :
    eventProb p (fun x=>x=z∨G.Adj z x)≤(Δ+1)*r := by
  classical
  let S := insert z (neighbors G z)
  have he : (fun x=>x=z∨G.Adj z x)=(fun x=>x∈S) := by
    funext x; apply propext; simp [S,neighbors,hostHits]
  rw [he]
  refine (finite_forbidden_mass_le p S r (fun x _=>hDom x)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hr
  have hC : (S.card:ℝ)≤(neighbors G z).card+1 := by
    exact_mod_cast card_insert_le z (neighbors G z)
  exact hC.trans (add_le_add_right hΔ 1)

/-- Given a revealed parent x and a distinct old label z, an undesired
edge to z uses at most B sites of the parent's roster; a collision
adds at most one. This is valid under any conditional non-uniform
label kernel satisfying the per-neighbor mass cap. -/
theorem forest_child_one_old_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : FiniteLaw V) (x z : V) (hxz : x≠z)
    (r B : ℝ) (hr : 0≤r) (hDom : ∀ y,G.Adj x y→p.mass y≤r)
    (hSupport : ∀ y,¬G.Adj x y→p.mass y=0)
    (hB : codegreeOff G x z≤B) :
    eventProb p (fun y=>y=z∨G.Adj z y)≤(B+1)*r := by
  classical
  let C := hostHits G x (neighbors G z)
  let S := insert z C
  have hC : (C.card:ℝ)≤B := by simpa [C,codegreeOff,hxz] using hB
  have hm : ∀ y,p.mass y≤r := by
    intro y
    by_cases h:G.Adj x y
    · exact hDom y h
    · rwa [hSupport y h]
  have hPr : eventProb p (fun y=>y=z∨G.Adj z y) ≤ eventProb p (fun y=>y∈S) := by
    unfold eventProb
    apply sum_le_sum
    intro y _
    by_cases hw : y=z∨G.Adj z y
    · by_cases hp : G.Adj x y
      · have hS : y∈S := by
          rcases hw with rfl|ha
          · exact mem_insert_self ..
          · exact mem_insert_of_mem (mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hp⟩)
        simp [hw,hS]
      · simp [hSupport y hp]
    · by_cases hS : y∈S <;> simp [hw,hS,p.nonneg]
  refine hPr.trans ((finite_forbidden_mass_le p S r (fun y _=>hm y)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ hr
  have hCard : (S.card:ℝ)≤(C.card:ℝ)+1 := by exact_mod_cast card_insert_le z C
  exact hCard.trans (add_le_add_right hC 1)

end
end JSP960.CriticalQuery.FixedSample
