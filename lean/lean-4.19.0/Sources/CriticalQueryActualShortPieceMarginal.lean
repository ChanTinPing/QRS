module

public import CriticalQueryReducedPieceNormalization
@[expose] public section

/-! The physical host's ordinary walk has column sums at most 4
under the half-to-double degree envelope. A bounded short piece,
started uniformly, therefore has an O(1/n) marginal at every role. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_host_ordinary_column_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (y : V) :
    (∑ x,(ordinaryNeighborLaw G Wh.nonemptyRow x).mass y)≤4 := by
  let D := FixedRawHostWindow.mean G
  have hD : 0<D := Wh.mean_pos
  have hL (x : V) : (ordinaryNeighborLaw G Wh.nonemptyRow x).mass y≤
      if x∈neighbors G y then 2/D else 0 := by
    unfold ordinaryNeighborLaw uniformRootLaw
    have hEq : y∈neighbors G x↔x∈neighbors G y := by
      unfold neighbors hostHits
      simp only [mem_filter,mem_univ,true_and,G.adj_comm y x]
    by_cases hx : x∈neighbors G y
    · simp only [ite_eq_left hx,ite_eq_left (hEq.mpr hx)]
      have hp : 0<((neighbors G x).card:ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr (Wh.nonemptyRow x))
      apply (div_le_div_iff₀ hp hD).mpr
      have hh := Wh.mean_min x
      change D/2≤((neighbors G x).card:ℝ) at hh
      linarith only [hh]
    · simp only [ite_eq_right hx,ite_eq_right (fun hv=>hx (hEq.mp hv)),le_refl]
  apply (sum_le_sum (fun x _=>hL x)).trans
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hh := Wh.mean_max y
  change ((neighbors G y).card:ℝ)≤2*D at hh
  have H := mul_le_mul_of_nonneg_right hh (show 0≤2/D by positivity)
  exact H.trans_eq (by field_simp [hD.ne']; ring)

theorem actual_short_piece_role_rare
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (d : V) (n : ℕ) (pa : Fin n→Option (Fin n)) (hP : ∀ i j,pa i=some j→j < i)
    (i : Fin n) (z : V) :
    letI : Nonempty V := ⟨d⟩
    (mapLaw (shortPieceLaw d (uniformFinite V) (ordinaryNeighborLaw G Wh.nonemptyRow) pa hP)
      (fun v=>v i)).mass z≤4^n/(Fintype.card V:ℝ) := by
  let : Nonempty V := ⟨d⟩
  have h := short_piece_every_marginal_bound d (uniformFinite V) (ordinaryNeighborLaw G Wh.nonemptyRow)
    (1/(Fintype.card V:ℝ)) 4 (by positivity) (by norm_num)
    (fun _=>le_rfl) (actual_host_ordinary_column_bound G Wh) n pa hP i z
  exact h.trans_eq (by ring)

#print axioms actual_short_piece_role_rare
end
end JSP960.CriticalQuery.FixedSample
