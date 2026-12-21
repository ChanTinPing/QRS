module

public import CriticalQueryTrueResidualForestLabelingFibers
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
universe u
variable {X : Type u} [DecidableEq X] [Fintype X]

/-- A real finite law matching the first-label marginal of the uniform
homomorphism assignment on every vertex, with its exact allowed support. -/
theorem forest_labeling_atom_of_messages (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c s : ForestShape) (p : Option X) (b : ℕ) (η U T : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hU : 0≤U) (hT : η+(b:ℝ)*U≤T)
    (hc : c.maxWidth≤b)
    (hav : ∑ x ∈ H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hsmall : T+Real.exp T*T^2≤1/2)
    (hS : 0<(forestLabelings H G (.cons c s) p).card) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    (∀ x ∈ H,|phi c x-1|≤η) →
    (∀ t,t.maxWidth≤b → ∀ x ∈ H,|forestBranchMessage H w P phi t x|≤U) →
    ∃ law : FiniteLaw X, ∀ x,
      law.mass x = (((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x)).card:ℝ) /
        ((forestLabelings H G (.cons c s) p).card:ℝ) ∧
      (x ∈ forestAllowed H G p → law.mass x≤3/((forestAllowed H G p).card:ℝ)) ∧
      (x ∉ forestAllowed H G p → law.mass x=0) := by
  classical
  dsimp only
  intro hphi hm
  let A := forestAdjMatrix G
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  let ψ := forestBranchPsi H w P phi c
  let F := forestAllowed H G p
  let a : ForestOccurrence b := (⟨c,hc⟩,0)
  have hF : F.Nonempty := by
    by_contra! h
    have h0 : F=∅ := not_nonempty_iff_eq_empty.mp h
    rw [forest_labelings_card_rec] at hS
    change 0<∑ x ∈ F,(forestLabelings H G c (some x)).card*(forestLabelings H G s p).card at hS
    simp [h0] at hS
  have hFH : ∀ x ∈ F,x ∈ H := fun x hx=> (mem_filter.mp hx).1
  have hwψ : ∀ x ∈ F, 1/2≤ψ x ∧ ψ x≤3/2 := by
    intro x hx
    have hh := forest_branch_psi_near_one H w P phi b a η U T hU hT hphi hm x (hFH x hx)
    change |ψ x-1| ≤ T+Real.exp T*T^2 at hh
    have hL := abs_le.mp (hh.trans hsmall)
    exact ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
  have hpψ : ∀ x ∈ F,0≤ψ x := fun x hx=>by have h := (hwψ x hx).1; linarith
  have hZψ : 0<∑ x ∈ F,ψ x := by
    obtain ⟨x,hx⟩:=hF
    exact sum_pos' hpψ ⟨x,hx,by have h := (hwψ x hx).1; linarith⟩
  let law := normalizedForestRow F ψ hpψ hZψ
  have hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y := by
    intro x hx y hy
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  obtain ⟨K,hK,hKψ⟩ := forest_host_raw_row_factor H A D c hD hN hA hd hav
  refine ⟨law,?_⟩
  intro x
  refine ⟨?_,?_,?_⟩
  · rw [forest_labelings_root_fiber_probability H G c s p x hS]
    change law.mass x=if x∈F then forestHostHom H A c x/(∑ y ∈ F,forestHostHom H A c y) else 0
    by_cases hx : x ∈ F
    · simp only [law,normalizedForestRow,if_pos hx]
      have he : (∑ y ∈ F,forestHostHom H A c y)=K*(∑ y ∈ F,ψ y) := by
        rw [mul_sum]
        exact sum_congr rfl (fun y hy=>hKψ y (hFH y hy))
      rw [hKψ x (hFH x hx),he]
      field_simp [hK.ne',hZψ.ne']
      ring
    · simp [law,normalizedForestRow,hx]
  · intro hx
    have h:=normalizedForestRow_atom F ψ (1/2) (3/2) (by norm_num) hF hwψ x hx
    change law.mass x ≤ (3/2:ℝ)/((1/2:ℝ)*(F.card:ℝ)) at h
    exact h.trans_eq (by ring)
  · intro hx
    simp [law,normalizedForestRow,show x ∉ F from hx]

end
end JSP960.CriticalQuery.FixedSample
