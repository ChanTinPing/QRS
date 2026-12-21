module

public import ZigzagRepairNextHighSuccess
public import ZigzagRepairNextHighMarginal
public import ZigzagRepairNextHighNoise
public import ZigzagMenuPrepare
public import ZigzagPosMomCost
@[expose] public section

/-! In the phase above one half, the fluctuation of the smaller
layer is negligible on the testing scale. The chosen budget is the
least failing integer on the fibre, so no simultaneous union bound
over integers is needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}
open MenuAnchor
variable {u A B : ℕ → ℕ} {δ d ζ v t ε : ℝ} {a r : ℕ}

set_option maxHeartbeats 1100000 in
theorem high_event (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hab : ∀ᶠ i in atTop, A i = B i+1) (lo : 1/2 < δ) (hi : δ < 1)
    (hd : max δ (1-δ) < d) (hd' : d < 1)
    (hv : 0.18 < v) (hs : 1-δ < 2*v) (hv' : 2*v < δ) (hdv : d-δ < v) (ht : v < t) :
    rare (u:=u) fun i => misses (u i) (A i) (B i) ⌊(u i:ℝ)^v⌋₊ ((u i:ℝ)^d) ((u i:ℝ)^t) := by
  have base := OrderAt.base h.large
  have hr := Distance.exceptional_rare h (by linarith)
  have ht' := CountGate.tail_sparse (w:=v) h (by linarith) hi
    (show (d+1)/2 < 1 by linarith) (show 0 < v/2 by linarith)
  have hc := count_tail h (base.power d) (by linarith [(max_lt_iff.mp hd).1])
  have hm := typical h (by linarith)
  have hz : rare (u:=u) fun i => Large.expunge (u i) (A i) 0 ((u i:ℝ)^v) :=
    Large.pruned h (m:=fun _ => 0) (Eventually.of_forall fun i => by simp)
      (base.power v) (by linarith)
  have hn := noisy_rare h hb lo hi hs
  have cutoff := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<6)).mul (base.power v)).add
    (OrderAt.fixed h.large zero_lt_one) h.large).smaller (base.power t) h.large
    (by rw [max_lt_iff];constructor <;> linarith)
  refine least_rare _ (hr.add (ht'.add (hc.add (hm.add (hz.add hn))))) ?_
  intro ε ep
  filter_upwards [hab,frames h hb (by linarith) hi.le hd hd' hdv,
    high_success h lo hi (max_lt_iff.mp hd).1 hd' (by linarith) hs hv' ep,cutoff]
      with i eq frame good price_bound G hg k hk hr hw
  simp only [mem_union,not_or] at hg
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hg
  have hc : (count (A i) G:ℝ) ≤ (u i:ℝ)^d :=
    le_of_not_gt fun bad => h₂ (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have ht : ¬ tooMany (A i) G := fun bad => h₃ (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have hn : |price (u i) (A i) (B i) * ((count (B i) G:ℝ)-expected (u i) (B i))| < (u i:ℝ)^v :=
    lt_of_not_ge fun bad => h₅ (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have hw' : (u i:ℝ)^v + 4*(u i:ℝ)^v + 1 ≤ Tilt.F (A i) k G + bump (u i) (A i) (B i) := by
    unfold MenuAnchor.read Menu.score at hw
    unfold bump
    linarith only [hw,(abs_lt.mp hn).2,price_bound]
  obtain ⟨q,hh,hp⟩ := prepare_high frame eq hk hr hc ht (by positivity) (by positivity) h₄ hw'
  exact good G h₀ h₁ hc k hk q hh hp

#print axioms high_event
end Response.Zigzag.Replica.Profile