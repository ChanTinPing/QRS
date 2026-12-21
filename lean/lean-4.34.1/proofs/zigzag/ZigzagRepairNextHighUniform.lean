module

public import ZigzagRepairNextHighPeak
@[expose] public section

/-! Simultaneous control of the sparse pairs, clipped first moment and
the surcharge, for every admissible pair of residual and top-class sizes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

variable {u B X : ℕ → ℕ} {δ d ζ v ε : ℝ}

def HighUniform (n b : ℕ) (d ζ v ε : ℝ) :=
  ∀ x k : ℕ, admissible n b x k → (n:ℝ)-(n:ℝ)^d ≤ x →
    Tests n x (b-1) k (topPoissonMean x k (b-1) /2 + (n:ℝ)^ζ) ε ∧
    topPoissonMean x k (b-1) /2 + (n:ℝ)^v ≤ (n:ℝ)^(0.75:ℝ)

theorem high_uniform (h : Peak u B δ) (lo : 1/2 < δ) (hi : δ < 1) (hd : d < 1)
    (hz : 1-δ < 2*ζ) (hv : v < 1/2) (he : 0 < ε) :
    ∀ᶠ i in atTop, HighUniform (u i) (B i) d ζ v ε := by
  by_contra hf
  rw [Filter.not_eventually,frequently_atTop] at hf
  unfold HighUniform at hf
  push Not at hf
  choose r hr x k hk room hfail using hf
  have hit : Tendsto r atTop atTop := tendsto_atTop.2 (fun z =>
    (eventually_ge_atTop z).mono fun i hi => hi.trans (hr i))
  have h' := take_peak h hit
  have hB := down_one h'
  have hs : ∀ᶠ i in atTop, 9499*(u ∘ r) i ≤ 10000*x i ∧ x i ≤ (u ∘ r) i :=
    Eventually.of_forall fun i => (hk i).1
  have hK := number_order (K:=k) (X:=x) h' (Eventually.of_forall hk)
  have hx := (part_order hB hs).1
  have g := high_peak hB hd hs (Eventually.of_forall room)
  have key := new_base (x:=x) hK h'.large hx
  have ord := Witness.poisson_rate g key
  have tilt := ord.div key
  have ht : OrderAt (u ∘ r) (fun i => topTilt (x i) (k i) (B (r i)-1)) (-δ) := by
    simpa only [Function.comp_apply,topTilt,show 2-(δ+1)-1 = -δ by ring] using old_base tilt g.large hx
  have base := OrderAt.base h'.large
  have hH := new_base (x:=x) (base.power ζ) h'.large hx
  have h6 := Witness.high_clip_window (k:=k) hB g hx key ht (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) he hH (by linarith)
  have hS := (old_base ord g.large hx).div (OrderAt.fixed h'.large (by norm_num : (0:ℝ) < 2))
  have fee := (hS.add (base.power v) h'.large).smaller (base.power 0.75) h'.large
    (by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨i,h₁,h₂⟩ := (h6.and fee).exists
  exact (not_lt_of_ge h₂.le) (hfail i h₁)

#print axioms high_uniform
end Response.Zigzag.Replica.Profile