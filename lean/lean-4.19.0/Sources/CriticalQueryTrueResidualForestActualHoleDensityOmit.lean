module

public import CriticalQueryTrueResidualForestActualHoleVariance
public import CriticalQueryTrueResidualForestActualHoleSize
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_actual_hole_signed_omit_many
    (G : SimpleGraph V) [DecidableRel G.Adj] (R S J : Finset V) (hSR : S⊆R)
    (p E : ℝ) (hp : 0≤p) (hE : 0≤E) (D : ℕ)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (hRows : ∀ I⊆J,let H := residualClosedHole G R (S\I)
      ∀ x∈H,|(∑ y∈H,forestAdjMatrix G x y)-p*(H.card:ℝ)|≤E) :
    let f := fun T=>forestAdjacencyDiscrepancy (residualClosedHole G R T) (forestAdjMatrix G) p
    let c := (D:ℝ)+1
    |f (S\J)-f S|≤(J.card:ℝ)*(2*c*E+2*c+p*c^2) := by
  let f := fun T=>forestAdjacencyDiscrepancy (residualClosedHole G R T) (forestAdjMatrix G) p
  let c := (D:ℝ)+1
  let L := 2*c*E+2*c+p*c^2
  have hL : 0≤L := by unfold L c; positivity
  change |f (S\J)-f S|≤(J.card:ℝ)*L
  induction J using Finset.induction_on with
  | empty => simp
  | @insert z J hz ih =>
    have hT := ih (fun I hI=>hRows I (hI.trans (subset_insert _ _)))
    rw [card_insert_of_not_mem hz,Nat.cast_add,Nat.cast_one]
    by_cases hzS : z∈S
    · have hSet : insert z (S\insert z J)=S\J := by
        ext x
        simp only [mem_insert,mem_sdiff]
        constructor
        · rintro (rfl|⟨hx,hn⟩)
          · exact ⟨hzS,hz⟩
          · exact ⟨hx,fun hj=>hn (Or.inr hj)⟩
        · rintro ⟨hx,hn⟩
          by_cases hxz : x=z
          · exact Or.inl hxz
          · exact Or.inr ⟨hx,fun h=>h.elim hxz hn⟩
      have hStep := forest_actual_hole_signed_insert G R (S\insert z J) z p E hp hE D
        (hDeg z (hSR hzS)) (hStar z) (hRows (insert z J) Subset.rfl)
      change |f (S\insert z J)-f (insert z (S\insert z J))|≤L at hStep
      rw [hSet] at hStep
      exact (abs_sub_le _ (f (S\J)) _).trans ((add_le_add hStep hT).trans_eq (by ring))
    · have hSet : S\insert z J=S\J := by
        ext x
        simp only [mem_sdiff,mem_insert]
        constructor
        · exact fun h=>⟨h.1,fun j=>h.2 (Or.inr j)⟩
        · exact fun hh=>⟨hh.1,fun hj=>hj.elim (fun e=>hzS (e ▸ hh.1)) hh.2⟩
      rw [hSet]
      exact hT.trans (mul_le_mul_of_nonneg_right (by linarith) hL)

omit [DecidableEq V] in
theorem forest_hole_normalized_density_transfer (G : SimpleGraph V)
    (H : Finset V) (p h : ℝ) (hh : 0<h) (hH : h≤H.card) (E : ℝ) (hE : 0≤E)
    (hSigned : |forestAdjacencyDiscrepancy H (forestAdjMatrix G) p|≤E) :
    |(∑ x∈H,∑ y∈H,forestAdjMatrix G x y)/(H.card:ℝ)^2-p|≤E/h^2 := by
  have hn : 0<(H.card:ℝ) := hh.trans_le hH
  rw [show (∑ x∈H,∑ y∈H,forestAdjMatrix G x y)/(H.card:ℝ)^2-p=
    forestAdjacencyDiscrepancy H (forestAdjMatrix G) p/(H.card:ℝ)^2 by
      unfold forestAdjacencyDiscrepancy
      field_simp [hn.ne']; ring]
  rw [abs_div,abs_of_nonneg (sq_nonneg (H.card:ℝ))]
  exact div_le_div₀ hE hSigned (pow_pos hh _) (pow_le_pow_left₀ hh.le hH 2)

end
end JSP960.CriticalQuery.FixedSample

