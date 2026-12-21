module

public import Response.Regular.TestNormal
public import Response.Regular.FirstCancellation
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

def normalizedTest (H : Labels C → Labels C → ℝ) (p t : ℝ) :=
  testFactor H (tensor (q p (Fintype.card C)) p) hardPair (rareRow H) t (pairPort p)

theorem port_cancellation {p t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 5 ≤ (Fintype.card C:ℝ))
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 0 < p) (small : Fintype.card C*p < 1) (hl : p < 1)
    (bl : Balanced (Fintype.card C) (d+1) p)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν)
    (sym : ∀ a b, H a b = H b a) :
    (∑ b, fiber (centres (d:=d)) (pairedLaw p) b *
      linearPart (centres (d:=d)) wordPorts (pairedLaw p) (normalizedTest H p t) b) = 0 := by
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have mp (a : Labels C) : 0 < pairPort p a :=
    mul_pos (port_pos hp hl small _) (port_pos hp hl small _)
  have ref (a : Labels C) : 0 < fiber (centres (d:=d)) (pairedLaw p) a := by
    have w := lt_of_lt_of_le (mp a) (paired_balance h bl z a).2.1
    linarith only [w]
  have v := valid_ports fp hz (sub_pos.mpr hl).ne' hq.ne'
  let K := tensor (C:=C) (q p (Fintype.card C)) p
  have kp (a b) : 0 ≤ K a b := (tensor_range hp.le hl hq.le a b).1
  have sp (a b) (e : 0 < H a b) : 0 < K a b := by
    refine (kp a b).lt_of_ne ?_
    intro g
    exact e.ne' (table_support law v (paired_positive hp small z) n
      (by change K a b * _ = 0; rw [← g,zero_mul]))
  have ordinary (a) (e : rareRow H a = false) : 0 < out H a := by
    have u : 0 < rareCut (Fintype.card C) := by unfold rareCut; positivity
    exact u.trans_le (le_of_not_gt (of_decide_eq_false e))
  have y := table_pos law n pos
  have a := word_margins fp hz law c
  have avail := compatible_output (out_nn y) (table_unit law n (coupling_sum c z)) hk hq hl bl
    (fun i => (a i).1) (fun j => (a j).2)
  exact first_cancellation centres ref v (tensor_unit (sub_pos.mpr hl).ne' hq.ne')
    (test_normalized y sym kp sp ht.le hb hardPair (rareRow H) ordinary avail mp)

end Response.Regular
