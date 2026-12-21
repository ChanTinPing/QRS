module

public import BookPrivateCavityBFLForwardScaling
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- A proper nonempty pinned copy quotient of a side fan loses at
least one actual codegree factor, uniformly over which overlap edges
were already tested. The proof uses the concrete rooted balance. -/
theorem ForwardSideFan.proper_overlap_scale {k : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (A : Finset (Fin (k+1)))
    (hA : A.Nonempty) (hProper : A ≠ Finset.univ)
    (J : Finset Edge) (hJ : J ⊆ F.edges.filter
      (fun e => e.1 ∈ I ∪ A.image F.label ∧ e.2 ∈ I ∪ A.image F.label))
    {N p : ℝ} (hN : 0 < N) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 1 ≤ N*p^2) :
    N^(k+1-A.card)*p^(F.edges.card-J.card) ≤
      (N^(k+1)*p^F.edges.card)/(N*p^2) := by
  have hJ' : J ⊆ F.subEdges A := by
    rw [← F.filtered_with_actual_roots I hI A]
    exact hJ
  have hSmall : J.card ≤ 2*A.card :=
    ((Finset.card_le_card hJ').trans (F.card_subEdges_le A)).trans (fan_side_slots_proper A hProper)
  have hA' : 1≤A.card := Finset.card_pos.mpr hA
  have ha : A.card ≤ k+1 := by
    simpa using (Finset.card_le_card (Finset.subset_univ A))
  have hj : J.card ≤ F.edges.card := (Finset.card_le_card hJ).trans
    (Finset.card_filter_le _ _)
  have hPow : (N*p^2) ≤ N^A.card*p^J.card := by
    calc
      _ ≤ (N*p^2)^A.card := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hA'
      _ = N^A.card*p^(2*A.card) := by rw [mul_pow,pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp1 hSmall) (by positivity)
  have hScale :
      (N^(k+1-A.card)*p^(F.edges.card-J.card))*(N^A.card*p^J.card) =
        N^(k+1)*p^F.edges.card := by
    rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hj]
  apply (le_div_iff₀ (by positivity : 0 < N*p^2)).mpr
  rw [← hScale]
  exact mul_le_mul_of_nonneg_left hPow (by positivity)

/-- The all-free overlap costs the entire rooted side fan scale,
which is at least N^(7/6) at the BFL cutoff. -/
theorem ForwardSideFan.full_overlap_scale {k : ℕ} (F : ForwardSideFan k)
    (M : ℕ) (hM : 3≤M) (hK : k+1=M-1)
    {N p : ℝ} (hN : 1≤N) (hp : N^(-(1/2:ℝ)+1/(M:ℝ))≤p) :
    N^(7/6:ℝ) ≤ N^(k+1)*p^F.edges.card := by
  have hE : F.edges.card = 2*M-1 := by
    rw [F.card_edges,hK]
    omega
  rw [hK,hE]
  exact side_core_scale_at_BFL_cutoff M hM hN hp

end JSP960.BookPrivateCavity

