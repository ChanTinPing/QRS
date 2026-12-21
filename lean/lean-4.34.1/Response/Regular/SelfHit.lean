module

public import Response.Regular.SelfSquares
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def hit (v : V) (s : Finset V) : ℝ := if v ∈ s then 1 else 0
def atSite (v x : V) : ℝ := if v = x then 1 else 0

include D in
theorem hit_partition {i : W} (hi : i ∈ U) (v : V) :
    (∑ ω ∈ t, hit v (branch src R U (r ω) i)) =
    ∑ j ∈ U.erase i, ∑ ω ∈ pinned t r i j, hit v (branch src R U (r ω) i) := by
  simp only [pinned,sum_filter]
  rw [sum_comm (s:=U.erase i)]
  refine sum_congr rfl fun ω hw => ?_
  simp [D.stays ω hw i hi,D.free ω hw i hi]

theorem hit_region (q : W → W) (turn : Function.Involutive q) (v x : V) :
    hit v (region src R U q x) ≤ atSite v x +
      ∑ i ∈ sockets src U x, hit v (branch src R U q i) := by
  have nn (i) (_ : i ∈ sockets src U x) : 0 ≤ hit v (branch src R U q i) := by
    unfold hit; positivity
  have a : 0 ≤ atSite v x := by unfold atSite; positivity
  unfold hit at *
  split
  next h =>
    rcases mem_insert.mp (cover src R U q turn x h) with e|m
    · exact le_add_of_le_of_nonneg (by simp [atSite,e]) (sum_nonneg nn)
    obtain ⟨i,hi,t⟩ := mem_biUnion.mp m
    exact le_add_of_nonneg_of_le a ((le_of_eq (ite_eq_left t).symm).trans (single_le_sum nn hi))
  next => exact add_nonneg a (sum_nonneg nn)

include D in
theorem hit_mean {Q : Finset W} (sub : U ⊆ Q) {z : W → ℝ} (pos : ∀ i, 0 ≤ z i)
    (v : V) (bound : ∀ i ∈ U, (∑ ω ∈ t, hit v (branch src R U (r ω) i)) ≤ z i * t.card)
    (x : V) : (∑ ω ∈ t, hit v (region src R U (r ω) x)) ≤
      (atSite v x + ∑ i ∈ sockets src Q x, z i) * t.card := by
  have h := sum_le_sum (s:=t) (fun ω hw => hit_region (U:=U) src R (r ω) (D.turn ω hw) v x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (t.card:ℝ),sum_comm] at h
  rw [add_mul,sum_mul]
  refine h.trans (add_le_add le_rfl ((sum_le_sum fun i hi => bound i (mem_filter.mp hi).1).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => mul_nonneg (pos i) (Nat.cast_nonneg _)))))
  exact filter_subset_filter _ sub

end Response.Regular.SelfClass
