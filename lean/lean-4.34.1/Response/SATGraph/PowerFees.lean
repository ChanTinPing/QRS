module

public import Response.SATGraph.PowerCount
@[expose] public section

/-!
# The entire sum of the entropy comparison errors

The same exponent works at every observation length and every
intermediate graph size; no selection of good times is needed.
-/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W


theorem insertion (hn : z ≤ n) (hu : n < N) (ht : t < T)
    (s : M.Safe n (n*b-(h+b)) (h+b) d) :
    Hi R (hide s (Fin N) t ε R ε) (-22) := by
  have base := base_hi R
  have v := W.words (n:=n+1) hu ht
  have N₁ := W.middle_lo (hn.trans (Nat.le_succ _))
  have eight : Hi R 8 1 := W.small (by norm_num) (by norm_num)
  have bill := (W.width2.mul W.tol.hi).mul (W.width2.mul (eight.mul base))
  have loss := (W.missing hn hu s).mul (v.mul base)
  have step := (base.mul (W.pin_count ht)).div N₁
  have freq := (W.four.mul base).mul
    (W.alphabet.mul (W.width2.div (N₁.root (b:=175) (by decide))))
  have last := (W.four.mul (W.width2.pow 2)).mul W.tol.hi
  exact (((bill.add loss).add step).add (freq.add last)).add (v.mul W.thin)

theorem volume_fee (hn : z ≤ n) : Hi R (boundary (n*b-(h+b)) b h) (-46) :=
  ((W.two.mul W.length).mul (W.holes.hi.add (W.two.mul W.length))).div
    ((W.stock hn).relax (le_add_of_nonneg_right zero_le_one))


theorem one_fee (hi : n ∈ Ico z N) : Hi R (fees W.road T n) 249 := by
  have ha := mem_Ico.mp hi
  let s := W.road.safe n ha.1 ha.2
  have ht : Hi R (↑(range T).card:ℝ) 270 := by rw [card_range]; exact W.pins.hi
  simp only [fees,dite_eq_left ha]
  exact ((W.pins.hi.mul (W.volume_fee ha.1)).add
    (sum_power ht fun _ h₀ => W.repair ha.1 ha.2 (mem_range.mp h₀) s)).add
    (sum_power ht fun _ h₀ => W.insertion ha.1 ha.2 (mem_range.mp h₀) s)

omit large [NeZero b] in
theorem duration : Hi R (↑(N-z:ℕ):ℝ) 400 :=
  W.main.hi.relax (by positivity) (Nat.cast_le.mpr (Nat.sub_le ..))

theorem full_fees : Hi R (∑ i ∈ Ico z N, fees W.road T i) 649 := by
  have ht : Hi R (↑(Ico z N).card:ℝ) 400 := by rw [Nat.card_Ico]; exact W.duration
  exact sum_power ht fun _ hi => W.one_fee hi

end Window
end Slate.Garden
end Response.SATGraph
