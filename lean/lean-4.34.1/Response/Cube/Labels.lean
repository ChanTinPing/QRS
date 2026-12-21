module

public import Response.Cube.Tape
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u : Station M X t B} {a : Chart X W (n+1) m} {A : Finset (Loc W m)}

def raw (a : Chart X W (n+1) m) (z : X.Ω) (t : ℝ) (j : Loc W m) : ℝ :=
  if a.slot j z ∈ Ideal.triple d (n+1) t then 3 else 0

theorem Tape.growth (h : Tape a s u A) (z : X.Ω) (hz : z ∈ u.ideal) :
    (u.K.card:ℝ) ≤ s.K.card + ∑ j ∈ A, a.raw z t j := by
  induction h with
  | start => simp
  | @step u v P j f _ new test ih =>
    specialize ih (test.ideal hz)
    rw [sum_insert new]
    rcases test.result with ⟨eq,_,off⟩|⟨eq,_,_,labels⟩
    · rw [eq,raw,ite_eq_right (off z hz),zero_add]
      exact ih
    · have on : a.slot j z ∈ Ideal.triple d (n+1) t := by
        intro i _
        obtain ⟨b,rfl⟩ := f.surjective i
        have hb : b.val ∈ v.K := by rw [eq]; exact mem_union.mpr (.inr b.property)
        have le := active_iff.mp (Station.ord hz).1 (⟨b.val,hb⟩ : v.K)
        change (a.slot j z (f b)).1 ≤ t
        exact (labels z b).symm.le.trans ((agrees _ hb).le.trans le)
      have extra : v.K.card ≤ u.K.card + 3 := by
        rw [eq]
        apply le_trans (card_union_le _ _)
        rw [event,others,children_card _ (a.proper j.1 j.2)]
      rw [raw,ite_eq_left on]
      linarith [show (v.K.card:ℝ) ≤ u.K.card+3 by exact_mod_cast extra]

theorem Tape.local (h : Tape a s u A) (z : X.Ω) (hz : z ∈ u.ideal) :
    W.card + (u.K.card:ℝ) - s.K.card ≤ localBill (a.data z) t := by
  have m : ∑ j ∈ A, a.raw z t j ≤ ∑ j, a.raw z t j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro i _ _; unfold raw; split <;> norm_num)
  have h' := h.growth z hz
  have eq : localBill (a.data z) t = W.card + ∑ j, a.raw z t j := by
    rw [localBill,sum_add_distrib,Fintype.sum_prod_type]
    congr 1
    · simp
    · apply sum_congr rfl
      intro e _
      unfold raw positives
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
  rw [eq]; linarith

end Response.Cube.Chart
