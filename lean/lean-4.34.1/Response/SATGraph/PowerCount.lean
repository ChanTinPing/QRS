module

public import Response.SATGraph.PowerCharges
@[expose] public section

/-! Costs of names, public bits, insertion failures, and exceptional
stocks. All counts here are lengths of codes, not sizes of codebooks. -/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite


theorem sum_power {I : Type} {s : Finset I} {f : I → ℝ} {R : ℝ} [Fact (2 ≤ R)]
    {a j : ℤ} (hc : Hi R s.card a) (hf : ∀ i ∈ s, Hi R (f i) j) :
    Hi R (∑ i ∈ s, f i) (a+j) := by
  refine (hc.mul (power_hi R j)).relax (sum_nonneg fun i hi => (hf i hi).nn) ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (hf i hi).bound


variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W

omit [NeZero b] large in
theorem pin_count (ht : t < T) : Hi R (t:ℝ) 270 :=
  W.pins.hi.relax (by positivity) (Nat.cast_le.mpr ht.le)

omit [NeZero b] in
theorem bit_count (hu : n ≤ N) (ht : t < T) :
    Hi R (Fintype.card (Bits D (Addr (Fin N) A b) n t)) 676 := by
  have hh : Hi R (n * (Fintype.card D:ℝ) +
      (t * (Fintype.card (Addr (Fin N) A b):ℝ) + t)) 676 :=
    ((W.middle_hi hu).mul W.labels).add (((W.pin_count ht).mul W.addr).add (W.pin_count ht))
  simpa only [Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Addr,At,Fintype.card_bool,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hh

omit [NeZero b] in
theorem edge_count (hu : n ≤ N) :
    Hi R (Fintype.card (pairSpace (Slot n b) (Slot n b))) 804 := by
  simp only [pairSpace,Slot,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_add]
  have hh := (W.middle_hi hu).mul W.length
  exact (hh.add hh).mul (hh.add hh)

omit [NeZero b] in
theorem words (hu : n ≤ N) (ht : t < T) :
    Hi R (↑(Fintype.card (Bits D (Addr (Fin N) A b) n t) +
      Fintype.card (pairSpace (Slot n b) (Slot n b)):ℕ):ℝ) 805 := by
  rw [Nat.cast_add]
  exact (W.bit_count hu ht).add (W.edge_count hu)

omit [NeZero b] in
theorem exceptional {x : ℝ} {j : ℕ} (hu : Hi R j 806) (hx : Hi R x (-996)) :
    Hi R (penalty j R x) (-188) :=
  (hx.mul (hu.mul (base_hi R))).add (hu.mul W.thin)

theorem missing (hn : z ≤ n) (hu : n < N)
    (s : M.Safe n (n*b-(h+b)) (h+b) d) : Hi R (stage s).lost (-996) := by
  refine W.short_pay.relax ?_ (M.mass_bad (W.positive.trans_le hn) hu.le
    (W.stock_pos hn) (Nat.sub_le ..) W.width.hi.nn)
  unfold Stage.lost
  rw [bad_avg]
  exact Probe.nonneg _ fun _ => by split <;> norm_num

theorem repair (hn : z ≤ n) (hu : n < N) (ht : t < T)
    (s : M.Safe n (n*b-(h+b)) (h+b) d) :
    Hi R (manage s (Fin N) t R) (-187) := by
  let e := Fintype.card (pairSpace (Slot n b) (Slot n b))
  let v := Fintype.card (Bits D (Addr (Fin N) A b) n t)
  have ht' : Hi R (↑(v+e+b*e:ℕ):ℝ) 806 := by
    rw [Nat.cast_add,Nat.cast_mul]
    exact (W.words hu.le ht).add (W.length.mul (W.edge_count hu.le))
  have hr := W.missing hn hu s
  exact (W.exceptional ((W.words hu.le ht).raise (by decide)) hr).add (W.exceptional ht' hr)

end Window
end Slate.Garden
end Response.SATGraph
