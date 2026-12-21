module

public import BookPrivateCavityWheelTail
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def wheelEmbeddings_equiv (N r : ℕ) (u : Fin N) :
    WheelEmbedding N r u.1 ≃ (Fin (r+3) ↪ {x : Fin N // x ≠ u}) where
  toFun p := ⟨fun i => ⟨p.rim i,fun h => p.noHub i (congrArg Fin.val h)⟩,
    fun _ _ h => p.rim.injective (congrArg Subtype.val h)⟩
  invFun p := ⟨⟨fun i => (p i).1,fun _ _ h => p.injective (Subtype.ext h)⟩,
    fun i h => (p i).2 (Fin.ext h)⟩
  left_inv p := by cases p; rfl
  right_inv p := by ext i; rfl

theorem wheelEmbeddings_card (N r : ℕ) (u : Fin N) :
    Fintype.card (WheelEmbedding N r u.1) = (N-1).descFactorial (r+3) := by
  classical
  rw [Fintype.card_congr (wheelEmbeddings_equiv N r u), Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_subtype_compl]
  simp

theorem wheel_all_alive (N r : ℕ) (u : Fin N) (g : Graph)
    (hcomplete : ∀ x y : Fin N, x ≠ y → edge x.1 y.1 ∈ g.toFinset) :
    motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g = Finset.univ := by
  classical
  ext p
  simp only [motifLive,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
    exact hcomplete u (p.rim k) (fun h => p.noHub k (congrArg Fin.val h.symm))
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
    exact hcomplete (p.rim k) (p.rim (rimNext k))
      (fun h => rimNext_ne k (p.rim.injective h).symm)

theorem complete_wheel_count (N r : ℕ) (u : Fin N) (g : Graph)
    (hcomplete : ∀ x y : Fin N, x ≠ y → edge x.1 y.1 ∈ g.toFinset) :
    (motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g).card =
      (N-1).descFactorial (r+3) := by
  rw [wheel_all_alive N r u g hcomplete,Finset.card_univ,wheelEmbeddings_card]

theorem pow_le_descFactorial_floor (n : ℕ) (k : ℕ) :
    (n-(k-1))^k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_sub_one,Nat.descFactorial_succ,pow_succ']
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.sub_le k 1) n) _).trans ih

theorem complete_wheel_relative (N r : ℕ) (u : Fin N) (g : Graph)
    (hcomplete : ∀ x y : Fin N, x ≠ y → edge x.1 y.1 ∈ g.toFinset) (hN : r+3 ≤ N) :
    let m := r+3
    let Y := ((motifLive (Finset.univ : Finset (WheelEmbedding N r u.1)) wheelRequired g).card : ℝ)
    1 - (m:ℝ)^2 / N ≤ Y/(N:ℝ)^m ∧ Y/(N:ℝ)^m ≤ 1 := by
  let m := r+3
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNm : (m:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hl := pow_le_descFactorial_floor (N-1) m
  rw [show N-1-(m-1) = N-m by dsimp [m]; omega] at hl
  have hu := (Nat.descFactorial_le_pow (N-1) m).trans (Nat.pow_le_pow_left (Nat.sub_le N 1) _)
  simp only [complete_wheel_count N r u g hcomplete]
  change 1 - (m:ℝ)^2/N ≤ ((N-1).descFactorial m : ℝ)/(N:ℝ)^m ∧ _
  constructor
  · have h : 1 - (m:ℝ)^2/N ≤ (1-(m:ℝ)/N)^m := by
      have hb := (binomial_decay_bounds m
        (div_nonneg (Nat.cast_nonneg _) hN0.le) ((div_le_one hN0).mpr hNm)).2
      rw [pow_two]
      rw [← mul_div_assoc] at hb
      linarith
    refine h.trans ?_
    rw [show 1 - (m:ℝ)/N = ((N:ℝ)-m)/N by field_simp [hN0.ne'],div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_sub hN]
    exact_mod_cast hl
  · exact (div_le_one (pow_pos hN0 _)).mpr (by exact_mod_cast hu)

end JSP960.BookPrivateCavity

