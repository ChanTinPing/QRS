module

public import Response.Regular.Changes
@[expose] public section

noncomputable section
namespace Response.Regular

def twoMissing (p : ℝ) (k d : ℕ) := 2 * Z p (k-1) d - Z p k d - Z p (k-2) d

variable {A : Type*} [Fintype A] [DecidableEq A] {p : ℝ} {a b : A}

theorem exactly_two_missing (w : A → ℝ) (nw : ∑ x, w x = 1) (S : Finset A)
    (eq : ∀ x ∈ S, w x = p) (d : ℕ) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    (∑ x : Fin d → A, if absent S x = {a,b} then wordMass w x else 0) =
      twoMissing p S.card d := by
  have g := only_missing w nw (S.erase b) (fun i hi => eq i (Finset.mem_of_mem_erase hi)) d
    (Finset.mem_erase.mpr ⟨ne,ha⟩)
  rw [Finset.card_erase_of_mem hb,Nat.sub_sub] at g
  unfold twoMissing
  rw [show 2 * Z p (S.card - 1) d - Z p S.card d - Z p (S.card-2) d =
      (Z p (S.card-1) d - Z p (S.card-2) d) - (Z p S.card d - Z p (S.card-1) d) by ring,
      ← g,← only_missing w nw S eq d ha,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have en : absent (S.erase b) x = (absent S x).erase b := by
    ext i
    simp only [absent,Finset.mem_sdiff,Finset.mem_erase]
    tauto
  rw [en]
  by_cases m : b ∈ absent S x
  · have e : (absent S x).erase b = {a} ↔ absent S x = {a,b} := by
      constructor
      · intro h
        rw [← Finset.insert_erase m,h,Finset.pair_comm]
      · intro h
        rw [h,Finset.pair_comm,Finset.erase_insert (by simp [Ne.symm ne])]
    have h : absent S x ≠ {a} := by intro h; simp [h,Ne.symm ne] at m
    simp [e,h]
  · have h : absent S x ≠ {a,b} := by intro h; simp [h] at m
    simp [h,Finset.erase_eq_of_notMem m]

theorem missing_pair_bound (w : A → ℝ) (nn : ∀ x, 0 ≤ w x) (nw : ∑ x, w x = 1)
    (S : Finset A) (eq : ∀ x ∈ S, w x = p) (d : ℕ) :
    (S.card.choose 2:ℝ) * twoMissing p S.card d ≤ Y p S.card d := by
  have e (s : Finset A) (h : s ∈ S.powersetCard 2) :
      twoMissing p S.card d = ∑ x : Fin d → A, if absent S x = s then wordMass w x else 0 := by
    obtain ⟨sub,hs⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp hs
    exact (exactly_two_missing w nw S eq d (sub (by simp)) (sub (by simp)) ne).symm
  rw [← Finset.card_powersetCard,← nsmul_eq_mul,← Finset.sum_const,
    Finset.sum_congr rfl e,Finset.sum_comm,← iid_Y w nw S eq d]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_ite_eq]
  have a := Finset.prod_nonneg (s:=Finset.univ) (fun i _ => nn (x i))
  split
  next h => rw [ite_eq_left (Finset.mem_powersetCard.mp h).2.ge]
  next => split <;> first | exact a | exact le_rfl

end Response.Regular
