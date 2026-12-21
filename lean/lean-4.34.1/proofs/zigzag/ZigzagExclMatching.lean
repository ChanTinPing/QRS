module

public import ZigzagExclSum
public import ZigzagTopVariation
@[expose] public section

/-! From a given matching to the actual conditional menu score. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

variable {k : ℕ} {V : Block n} {T : Finset (Label n (b+1))}
  {e w d z B : ℝ}

def center (n b : ℕ) (e : ℝ) := -(1-exp (-e))*(expected n b + e*expected n b)

def close (n b k : ℕ) (e w B : ℝ) :=
  ∀ s : ℕ, s ≤ w → Tilt.fits n (b+1) s →
    e * |Tilt.topCount n (b+1) k s - e * expected n b| ≤ B

theorem centered {s : ℕ} (he : 0 ≤ e)
    (hc : e * |Tilt.topCount n (b+1) k s - e * expected n b| ≤ B) :
    charge n b e w d z - (1-exp (-e))*Tilt.topCount n (b+1) k s ≤
      expense n b e w d + n*z + B + center n b e := by
  have he' : 0 ≤ 1-exp (-e) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have he'' : 1-exp (-e) ≤ e := by linarith [add_one_le_exp (-e)]
  have hh := (mul_le_mul_of_nonneg_left
    (neg_le_abs (Tilt.topCount n (b+1) k s - e * expected n b)) he').trans
    ((mul_le_mul_of_nonneg_right he'' (abs_nonneg _)).trans hc)
  unfold charge center
  linarith

theorem per_matching {Y : Finset (Label n (b+1))}
    (h : Ready n b e w d r z) (hy : Typical Y w d r z)
    (hK : Tilt.Bracket n (b+1) k) (hk : k ≤ n)
    (hc : close n b k e w B)
    (ht : T ⊆ Y) (ha : apart T) (hf : Tilt.fits n (b+1) T.card) :
    (∑ P ∈ parts (used T)ᶜ (b+1) (k-T.card), partitionSum Y e b P) ≤
      (fibre Y).card * n *
        exp (expense n b e w d + n*z + B + center n b e) * Tilt.weight k T := by
  let V := (used T)ᶜ
  have hn : 0 < n := by have := h.base; have := h.fits; omega
  have hv : V.card = n-T.card*(b+1) := by unfold V; rw [card_compl,Fintype.card_fin,covered ha]
  have hx : n ≤ V.card + Y.card*(b+1) := by
    rw [hv]
    have := Nat.mul_le_mul_right (b+1) (card_le_card ht)
    omega
  have hj : T.card < k := by
    have ht' := (hK.room (Tilt.budget hf)).1
    exact_mod_cast sub_pos.mp ht'
  have hsz : T.card*(b+1) < n := by
    unfold Tilt.fits at hf
    rw [mul_assoc] at hf
    omega
  have hX : (V.card:ℝ) = Tilt.X n (b+1) T.card := by
    rw [hv,Nat.cast_sub hsz.le,Nat.cast_mul]
    rfl
  have hJ : ((k-T.card:ℕ):ℝ) = Tilt.J k T.card := Nat.cast_sub hj.le
  let y := Tilt.yStar (b+1) (V.card:ℝ) (k-T.card:ℕ)
  have hp := centered (w := w) (d := d) (z := z) h.tag
    (hc T.card ((Nat.cast_le.mpr (card_le_card ht)).trans hy.size) hf)
  rw [Tilt.topCount,← hX,← hJ,Nat.add_sub_cancel] at hp
  rw [Tilt.weight,ite_eq_left ⟨ha,hf⟩,Tilt.termWeight,← hX,← hJ]
  refine (weighted_partitions h hy (Nat.sub_le k T.card |>.trans hk) hx).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (marked_tilted V (by have := h.base;omega : 1 ≤ b) (by omega : 1 ≤ k-T.card)
      (by omega : 1 ≤ V.card) y e) (by positivity)) ?_
  have hv' : (V.card:ℝ) ≤ n := by exact_mod_cast (show V.card ≤ n by omega)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv' (exp_pos _).le) (by positivity)) ?_
  rw [show ∀ x y a b : ℝ, x*y*(a*b) = x*a*(y*b) from fun _ _ _ _ => by ring,
    mul_assoc ((fibre Y).card * (n:ℝ)),← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  unfold discount y
  linarith only [hp]
#print axioms per_matching

end Response.Zigzag.Replica.Laplace
end
