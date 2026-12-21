module

public import Response.Regular.LowOverlap
public import Response.Regular.StarProfile
@[expose] public section

open Real Finset
noncomputable section
namespace Response.Regular.Low

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ} (g : FixedInput C n p)

def price (p : ℝ) (a : Labels C) :=
  log (plantedLetter C p a.1) + log (plantedLetter C p a.2)

def reference (p : ℝ) (a b : Labels C) :=
  productTable (tensor (q p (Fintype.card C)) p) (pairPort p) a b

def rate (k d : ℕ) (p : ℝ) := log (Z p k d) - d/2 * log (q p k)

include g

omit [DecidableEq C] in
theorem limits : 0 < p ∧ p < 1 ∧ Fintype.card C*p < 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < 2 by decide).trans_le g.many)
  have a : 0 < p := g.letter (some i)
  have b : Fintype.card C*p < 1 := sub_pos.mp (g.letter none)
  have c : (2:ℝ) ≤ Fintype.card C := by exact_mod_cast g.many
  exact ⟨a,by nlinarith,b⟩

theorem ref_ports : PortLaw (pairedLaw p) (wordPorts (C:=C) (d:=n)) (reference p) :=
  valid_ports g.equation g.norm (sub_pos.mpr (limits g).2.1).ne' g.qpos.ne'

theorem positive (x : TwoWords C n) : 0 < pairedLaw p x :=
  paired_positive (limits g).1 (limits g).2.2 g.star_pos x

theorem word_log (x : GoodWord C (n+1)) :
    log (starLaw p x.val) = (∑ i, log (plantedLetter C p (x.val i))) -
      log (Z p (Fintype.card C) (n+1)) := by
  rw [starLaw,ite_eq_left x.property,wordMass,
    log_div (prod_pos (fun _ _ => g.letter _)).ne' g.star_pos.ne',
    Real.log_prod fun _ _ => (g.letter _).ne']

theorem pair_log (x : TwoWords C n) :
    log (pairedLaw p x) = (∑ i, price p (wordPorts x i).2) -
      2 * log (Z p (Fintype.card C) (n+1)) := by
  have a := good_positive (limits g).1 (limits g).2.2 g.star_pos
  rw [pairedLaw, log_mul (a x.1).ne' (a x.2).ne',word_log g,word_log g]
  simp only [wordPorts,doublePort,price,sum_add_distrib]
  ring

theorem ref_log (a b : Labels C) (h : reference p a b ≠ 0) :
    log (reference p a b) = price p a + price p b - 2*log (q p (Fintype.card C)) := by
  unfold reference productTable at *
  rw [← planted_tensor g.equation g.norm (sub_pos.mpr (limits g).2.1).ne' g.qpos.ne',
    head_formula g.equation g.norm,head_formula g.equation g.norm] at h ⊢
  split_ifs at * <;> try simp at h
  have z (i j) := div_pos (mul_pos (g.letter i) (g.letter j)) g.qpos
  rw [log_mul (z _ _).ne' (z _ _).ne',log_div (mul_pos (g.letter _) (g.letter _)).ne' g.qpos.ne',
    log_div (mul_pos (g.letter _) (g.letter _)).ne' g.qpos.ne',
    log_mul (g.letter _).ne' (g.letter _).ne',log_mul (g.letter _).ne' (g.letter _).ne']
  unfold price
  ring

end Response.Regular.Low
