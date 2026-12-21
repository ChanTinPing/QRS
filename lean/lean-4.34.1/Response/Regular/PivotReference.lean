module

public import Response.Regular.PivotBase
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ} (g : FixedInput C n p)
include g

theorem single_base :
    Base (fun x : GoodWord C (n+1) => portPair x.val) (fun x => starLaw p x.val)
      (headTable p n) (fun a => log (plantedLetter C p a))
      (log (Z p (Fintype.card C) (n+1))) (log (q p (Fintype.card C))) := by
  refine ⟨by omega,good_positive (Low.limits g).1 (Low.limits g).2.2 g.star_pos,
    good_total g.star_pos,?_,Low.word_log g,?_⟩
  · intro F
    exact (good_sum p (fun x : Fin (n+1) → Option C =>
      ∑ i, F (portPair x i).1 (portPair x i).2)).trans (star_ports p F)
  · intro a b h
    rw [head_formula g.equation g.norm] at h ⊢
    split
    next t =>
      rw [log_div (mul_pos (g.letter _) (g.letter _)).ne' g.qpos.ne',
        log_mul (g.letter _).ne' (g.letter _).ne']
    next t => simp [t] at h

theorem double_base :
    Base (wordPorts (C:=C) (d:=n)) (pairedLaw p) (Low.reference p) (Low.price p)
      (2*log (Z p (Fintype.card C) (n+1))) (2*log (q p (Fintype.card C))) :=
  ⟨by omega,Low.positive g,paired_total g.star_pos,Low.ref_ports g,Low.pair_log g,Low.ref_log g⟩

end Response.Regular.Pivot
