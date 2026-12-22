module

public import LegacyCodeWords
public import PriorCode
@[expose] public section

/-! # Preserve the original path distance after planting the short initial segment

The label map is onto. This makes every choice of the planted bonds
available, while retaining the original number of codewords. Both
the raw overlap and the overlap of the path transforms change by at
most twice the number of possibly altered positions.
-/

namespace LegacyCode
open SpinChain Real PriorCode
noncomputable section

variable {L : ℕ}

structure Design (L : ℕ) where
  large : 128 ≤ L
  base : Index L → Spin L
  apart : ∀ i j, i ≠ j → Separate (base i) (base j)
  pick : Spin (L/128) → Index L
  label : Index L → Spin (L/128)
  left : Function.LeftInverse label pick

theorem design (hL : 128 ≤ L) : Nonempty (Design L) := by
  have hc : Fintype.card (Spin (L/128)) ≤ Fintype.card (Index L) := by
    rw [show Fintype.card (Spin (L/128)) = 2^(L/128) by simp [Spin], show Fintype.card (Index L) = ⌊exp (L/100)⌋₊ from Fintype.card_fin _]
    apply Nat.le_floor
    push_cast
    have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) he (L/128)).trans ?_
    rw [← exp_natCast_mul,exp_le_exp]
    have : (128:ℝ)*(L/128:ℕ) ≤ L := by exact_mod_cast (show 128*(L/128) ≤ L by omega)
    linarith
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨c,hc⟩ := LegacyCode.code hL
  exact ⟨⟨hL,c,hc,f,Function.invFun f,Function.leftInverse_invFun f.injective⟩⟩

def Design.word (D : Design L) (i : Index L) :=
  plant (fun _ => D.base i) (D.label i)

theorem Design.chosen (D : Design L) (x : Spin (L/128)) :
    D.word (D.pick x) = plant (D.base ∘ D.pick) x := by
  unfold word
  rw [D.left x]
  rfl

private theorem changed (x y u v : Spin L) {r : ℕ} (hr : r ≤ L)
    (hx : ∀ i : Fin L, r ≤ i.val → x i = u i)
    (hy : ∀ i : Fin L, r ≤ i.val → y i = v i) :
    |raw x y - raw u v| ≤ (r:ℝ)*2 := by
  rw [raw_eq,raw_eq,← Finset.sum_sub_distrib]
  let f := fun i => site (x,y) i - site (u,v) i
  have he : (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range r, f i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hr)
    intro i hi hi'
    have h := Finset.mem_range.mp hi
    have hn : r ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi')
    simp [f,site,SpinChain.sign,h,hx ⟨i,h⟩ hn,hy ⟨i,h⟩ hn]
  change |∑ i ∈ Finset.range L, f i| ≤ _
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (i : ℕ) : |f i| ≤ 2 := by
    unfold f
    exact (abs_sub _ _).trans (by rw [abs_site,abs_site]; norm_num)
  simpa using (Finset.sum_le_sum (s := Finset.range r) (fun i _ => hu i))

private theorem Design.tail (D : Design L) (j : Index L) (i : Fin L)
    (h : 2*(L/128) ≤ i.val) : D.word j i = D.base j i := by
  unfold word plant
  exact dite_eq_right (by omega)

private theorem Design.path_tail (D : Design L) (j : Index L) (i : Fin L)
    (h : 2*(L/128)+1 ≤ i.val) : path (D.word j) i = path (D.base j) i := by
  have hp : 0 < i.val := by omega
  have h' : i.val-1 < L := by omega
  simp only [path, dite_eq_left hp, D.tail j i (by omega), D.tail j ⟨i.val-1,h'⟩ (by dsimp; omega)]

theorem Design.both (D : Design L) {i j : Index L} (h : i ≠ j) :
    |raw (D.word i) (D.word j)| < (L:ℝ)/3 ∧
    |raw (path (D.word i)) (path (D.word j))| < (L:ℝ)/3 := by
  have hl := D.large
  have hl' : (128:ℝ) ≤ L := by exact_mod_cast hl
  have hm : (128:ℝ)*(L/128:ℕ) ≤ L := by exact_mod_cast (show 128*(L/128) ≤ L by omega)
  obtain ⟨ha,hb⟩ := D.apart i j h
  have ha' := changed _ _ _ _ (by omega : 2*(L/128) ≤ L) (D.tail i) (D.tail j)
  have hb' := changed _ _ _ _ (by omega : 2*(L/128)+1 ≤ L) (D.path_tail i) (D.path_tail j)
  push_cast at ha' hb'
  constructor
  · linarith [abs_sub_abs_le_abs_sub (raw (D.word i) (D.word j)) (raw (D.base i) (D.base j))]
  · linarith [abs_sub_abs_le_abs_sub (raw (path (D.word i)) (path (D.word j))) (raw (path (D.base i)) (path (D.base j)))]

theorem Design.overlap_lt (D : Design L) {i j : Index L} (h : i ≠ j) :
    |overlap (D.word i,D.word j)| < 1/2 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by have := D.large; omega)
  rw [overlap_eq,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  linarith [(D.both h).1]

def stepEdge (i : Fin L) : Edge L :=
  (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, i)

def different (x y : Spin L) :=
  Finset.univ.filter fun i : Fin L => 0 < i.val ∧ bond x (stepEdge i) ≠ bond y (stepEdge i)

theorem step_sign (x : Spin L) (i : Fin L) (hi : 0 < i.val) :
    signB (path x i) = bond x (stepEdge i) := by
  rw [bond,at_fin,at_fin]
  simp only [path,dite_eq_left hi,stepEdge]
  cases x ⟨i.val-1,by omega⟩ <;> cases x i <;> norm_num [signB]

private theorem raw_count (x y : Spin L) :
    raw x y = (L:ℝ) - 2 * (Finset.univ.filter (fun i : Fin L => x i ≠ y i)).card := by
  have hh (i : Fin L) : site (x,y) i = 1 - 2 * (if x i ≠ y i then 1 else 0 : ℝ) := by
    simp only [site,at_fin]
    cases x i <;> cases y i <;> norm_num [signB]
  simp only [raw,hh,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter]
  simp

theorem Design.path_count (D : Design L) {i j : Index L} (h : i ≠ j) :
    L-1 ≤ 4 * (different (D.word i) (D.word j)).card := by
  let x := D.word i
  let y := D.word j
  let S := Finset.univ.filter (fun i : Fin L => path x i ≠ path y i)
  have hl := D.large
  let z : Fin L := ⟨0,by omega⟩
  have hs : S ⊆ insert z (different x y) := by
    intro t ht
    have hh := (Finset.mem_filter.mp ht).2
    by_cases h0 : t.val = 0
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
    have hp : 0 < t.val := by omega
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,?_⟩))
    rw [← step_sign _ t hp, ← step_sign _ t hp]
    change path x t ≠ path y t at hh
    cases ha : path x t <;> cases hb : path y t <;> simp_all [signB] <;> norm_num
  have hh : raw (path x) (path y) < (L:ℝ)/3 :=
    (le_abs_self _).trans_lt (D.both h).2
  rw [raw_count] at hh
  change (L:ℝ) - 2 * S.card < (L:ℝ)/3 at hh
  have hc : L < 3 * S.card := by exact_mod_cast (show (L:ℝ) < 3 * S.card by linarith)
  have hh' := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  change L-1 ≤ 4 * (different x y).card
  omega

end
end LegacyCode
