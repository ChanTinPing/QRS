module

public import Response.Zigzag.Joint
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

def slice (s : Label n b) (j : ℕ) :=
  univ.filter (fun t : Label n b => (s.val ∩ t.val).card = j)

theorem slice_bound (s : Label n b) (j : ℕ) :
    (slice s j).card ≤ b.choose j * (n-b).choose (b-j) := by
  have hs := (mem_powersetCard.mp s.property).2
  let T := powersetCard j s.val ×ˢ powersetCard (b-j) s.valᶜ
  have ht : T.card = b.choose j * (n-b).choose (b-j) := by
    simp only [T,card_product,card_powersetCard,card_compl,Fintype.card_fin,hs]
  rw [← ht]
  apply card_le_card_of_injOn (fun t => (s.val ∩ t.val, t.val \ s.val))
  · intro t h
    have hj := (mem_filter.mp h).2
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨inter_subset_left,hj⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · exact fun _ he => mem_compl.mpr (mem_sdiff.mp he).2
    have h' := card_sdiff_add_card_inter t.val s.val
    rw [inter_comm,hj,(mem_powersetCard.mp t.property).2] at h'
    dsimp only
    omega
  intro u _ v _ he
  simp only [Prod.mk.injEq] at he
  apply Subtype.ext
  ext i
  have ha := Finset.ext_iff.mp he.1 i
  have hb := Finset.ext_iff.mp he.2 i
  simp only [mem_sdiff,mem_inter] at ha hb
  tauto

theorem far (s : Label n b) {j : ℕ} (hj : j ≤ b) :
    (slice s j).card * (n+1-j)^j ≤ (n.choose b) * (b^2)^j := by
  have hx : (n-j).choose (b-j) * (n+1-j)^j ≤ n.choose b * b^j := by
    apply le_trans (Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial j))
    refine le_trans ?_ (Nat.mul_le_mul_left _ (b.descFactorial_le_pow j))
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    have he := Nat.choose_mul (n := n) hj
    exact le_of_eq (by
      calc
        _ = j.factorial * (n.choose j * (n-j).choose (b-j)) := by ring
        _ = _ := by rw [← he]; ring)
  apply le_trans (Nat.mul_le_mul_right _ ((slice_bound s j).trans
    (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_mono _ (by omega : n-b ≤ n-j)))))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ hx).trans
  rw [pow_right_comm]
  exact le_of_eq (by ring)

theorem close (s : Label n b) {j : ℕ} (hj : j ≤ b) :
    (slice s j).card ≤ (b*n)^(b-j) := by
  apply (slice_bound s j).trans
  rw [mul_pow,← Nat.choose_symm hj]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le n b) _))
end Response.Zigzag
