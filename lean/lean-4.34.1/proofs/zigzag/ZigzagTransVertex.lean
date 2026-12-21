module

public import ZigzagTransDegree
@[expose] public section

/-! Union bound over the roots of the hole graph. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Cover

def highDegree (n b : ℕ) (d : ℝ) := univ.filter fun G : Graph n => ¬ Degree (Zigzag.holes (seen G b)) d

theorem degree_bound (hb : 1 ≤ b) (hn : 0 < n)
    (he : expected n (b+1) ≤ expected n b) {d w : ℝ} (hw : 0 < w)
    (ht : w*((b:ℝ)+1)^2 ≤ d)
    (hi : 2*premium b*expected n b*((b:ℝ)+1) ≤ (n:ℝ)*(w*log 2/2)) :
    fraction (highDegree n b d ∩ (Cover.bad n b)ᶜ) ≤ (n:ℝ)/(w*log 2/8)^4 := by
  let A := highDegree n b d ∩ (Cover.bad n b)ᶜ
  let y := w*log 2/2
  have py : 0 < y := by unfold y; positivity
  have moment (x : Fin n) : (∑ G ∈ (Cover.bad n b)ᶜ, (2:ℝ)^load b G x) ≤
      Fintype.card (Graph n)*exp y := by
    refine (load_moment n b x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    have a := intensity_bound ({x} : Block n) (by simpa using hb) (prem_nn b) he
    simp only [card_singleton,Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at a
    exact le_of_mul_le_mul_left (a.trans hi) (Nat.cast_pos.mpr hn)
  have point (G : Graph n) (h : G ∈ A) :
      exp (y+y) ≤ ∑ x, (2:ℝ)^load b G x := by
    have h' := (mem_filter.mp (mem_inter.mp h).1).2
    unfold Degree at h'
    push Not at h'
    obtain ⟨x,hx⟩ := h'
    refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ x))
    have p := Nat.cast_le (α := ℝ) |>.mpr (degree_load b G x)
    push_cast at p
    have bound : w < load b G x :=
      lt_of_mul_lt_mul_right (ht.trans_lt (hx.trans_le p)) (by positivity)
    have l := mul_le_mul_of_nonneg_right bound.le (show 0 ≤ log 2 by positivity)
    have hs := exp_le_exp.mpr (by linarith only [l] : w*log 2/2+w*log 2/2 ≤ load b G x*log 2)
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)] at hs
    exact hs
  have sum := sum_le_sum (s := A) fun G hg => point G hg
  rw [sum_const,nsmul_eq_mul,sum_comm,exp_add] at sum
  have h : ∑ x : Fin n, ∑ G ∈ A, (2:ℝ)^load b G x ≤
      n * (Fintype.card (Graph n) * exp y) := by
    have sum' := sum_le_sum (s := (univ : Finset (Fin n))) fun x _ => (sum_le_sum_of_subset_of_nonneg (show A ⊆ (Cover.bad n b)ᶜ from inter_subset_right)
      (fun _ _ _ => by positivity)).trans (moment x)
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using sum'
  have h' : (A.card:ℝ)*exp y ≤ n*Fintype.card (Graph n) := by
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using sum.trans h) (exp_pos y)
  have low : (w*log 2/8)^4 ≤ exp y := by
    have a : w*log 2/8 ≤ exp (y/4) := by
      unfold y
      linarith only [Real.add_one_le_exp (w*log 2/2/4)]
    refine (pow_le_pow_left₀ (by positivity) a 4).trans_eq ?_
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans h'
#print axioms degree_bound

end Response.Zigzag.Replica.FibreRepair.Transition
end
