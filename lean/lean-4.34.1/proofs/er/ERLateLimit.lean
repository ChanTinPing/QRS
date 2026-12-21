module

public import ERLateArray
@[expose] public section

/-! No early row estimates are required. The terminal transcript cost and
the first size can both use a power smaller than one of the host size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} (hd : 0 < d)
    (H : ℕ → ℕ → ℕ)
    (P : ∀ l i, Stages (Z l) (B l) (H l i))
    (D : ∀ l i, (I d l i → Z l) → Probe.Law (MarkedSample (M d l i) k))

variable (U : ℕ → ℕ → ℕ)

def endPrice (d : ℝ) (l i u : ℕ) :=
  (2*u+6*B l:ℝ) * (1+2*log (2*(M d l i)+1:ℝ))

def Late :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop,
    ∃ f : Pins (Z l) (B l) (H l i),
      Paid (tag hd l) (P l i) f (U l i) (N d l i) (ε*B l) (endPrice d l i (U l i))

variable {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (room : ∀ᶠ l in atTop, ∀ᶠ i in atTop, H l i ≤ U l i ∧ (U l i:ℝ) ≤ (host i:ℝ)^a)

include ha lt room in
theorem late_cost (e : Late hd H P U) : FixedCost hd H P := by
  intro ε he
  have pos : 0 < ε/d := div_pos he hd
  filter_upwards [room,e (ε/d) pos] with l r pay
  have small : Small d (fun _ => l) (U l) := reserve_small_of_blocks hd ha lt
    (r.mono fun _ h => h.2) ((eventually_ge_atTop (B l ^ 2)).mono fun _ h => by unfold host; omega)
  filter_upwards [r,pay,enough_macros hd small,small.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))] with i hi hp big fee
  obtain ⟨f,hf⟩ := hp
  have cost := paid_cost _ _ f (B_pos l) hi.1 (mul_nonneg pos.le (Nat.cast_nonneg _)) big hf
  have hn : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  change endPrice d l i (U l i) / host i < ε/4 at fee
  rw [div_lt_iff₀ hn] at fee
  have den := (div_le_iff₀ hn).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have pay' : (N d l i:ℝ) * (ε/d*B l) ≤ ε/2*host i := by
    have := mul_le_mul_of_nonneg_left den pos.le
    rw [M,Nat.cast_mul] at this
    field_simp at this ⊢
    linarith only [this]
  refine cost.trans ?_
  change _ + endPrice d l i (U l i) + endPrice d l i (U l i) ≤ _
  linarith only [pay',fee]

include ha lt room in
theorem raw_late [NeZero k]
    (proj : ∀ l i z, push (D l i z) (observe (H l i)) = P l i (N d l i) z)
    (e : Late hd H P U) (dec : Decay hd H D) : RawRepair k d :=
  raw_fixed_cost hd H P D proj ha lt
    (room.mono fun _ r => r.mono fun _ h => (Nat.cast_le.mpr h.1).trans h.2)
    (late_cost hd H P U ha lt room e) dec

#print axioms raw_late
end Response.ERLower.Macro
