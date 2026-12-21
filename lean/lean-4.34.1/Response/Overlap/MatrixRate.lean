module

public import Response.Overlap.CostCases
public import Response.Overlap.Mixed
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → I → ℝ} {k d δ b c v : ℝ}
theorem matrix (H : Window k d) (B : Band k d δ b c v) (h : Bistochastic x)
    (hk : k = Fintype.card I) (r : I → ℝ)
    (ha : ∀ i, Allow k d δ v (x i) (r i))
    (hl : ∃ i j, δ ≤ x i j) (hu : ∃ i, ∀ j, x i j ≤ 1-δ) :
    ∑ i, r i ≤ -(0.4:ℝ) := by
  have row (i : I) : Row k (x i) := ⟨hk,h.nn i,h.row i⟩
  by_cases hs : ∃ i, r i ≤ -1
  · exact intermediate r (by linarith [H.size]) hk
      (fun i => bounded H B (row i) (ha i)) hs
  have hc (i : I) := (classify H B (row i) (ha i))
  let A := univ.filter fun i => ∃ j, 1-δ < x i j
  have hA (i) (hi : i ∈ A) : ∃ j, Peak k (x i) (r i) j := by
    rcases hc i with ha'|⟨j,hj,_⟩|hj
    · obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      linarith [ha'.2 j,B.top]
    · exact ⟨_,hj⟩
    exact (hs ⟨i,hj⟩).elim
  have hC (i) (hi : i ∈ Aᶜ) : Flat k (x i) (r i) ∧ ∀ j, x i j < δ := by
    rcases hc i with ha'|⟨j,_,hj⟩|hj
    · exact ha'
    · exact (mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,j,hj⟩)).elim
    exact (hs ⟨i,hj⟩).elim
  obtain ⟨i,j,hij⟩ := hl
  obtain ⟨l,hl⟩ := hu
  let p (a : I) := if ht : a ∈ A then (hA a ht).choose else a
  have hi : i ∈ A := by
    by_contra hn
    exact hij.not_gt ((hC i (mem_compl.mpr hn)).2 j)
  have he : l ∈ Aᶜ := by
    apply mem_compl.mpr
    intro ht
    obtain ⟨a,ha'⟩ := (mem_filter.mp ht).2
    exact ha'.not_ge (hl a)
  apply mixed h r A p hk H.size ⟨i,hi⟩ ⟨l,he⟩ _ (fun a ht => (hC a ht).1)
  intro a ht
  unfold p
  rw [dite_eq_left ht]
  exact (hA a ht).choose_spec
end Response.Overlap
