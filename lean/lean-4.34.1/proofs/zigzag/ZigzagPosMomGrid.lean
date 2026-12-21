module

public import ZigzagPosMomPlain
public import ZigzagPosMomFit
@[expose] public section

/-! Finite pigeonholing replaces anti-concentration. All normalized
single terms are large and all retained pairs are small at one cut
in a prescribed interval, with the ordinary tail as reference. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

theorem small_drop (P : Law) (u : ℕ → ℝ) {J : ℕ} {ε : ℝ} (hj : 1 < J*ε) :
    ∃ j < J, P.ev (step (u j)) ≤ P.ev (step (u (j+1)))+ε := by
  by_contra! bad
  have b (i : ℕ) (hi : i ≤ J) : P.ev (step (u i))+i*ε ≤ P.ev (step (u 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith only [ih (by omega),bad i hi]
  linarith only [b J le_rfl,(law_tail_bounds P (u 0)).2,(law_tail_bounds P (u J)).1,hj]

structure Window {x b : ℕ} (hb : 3 ≤ b) (Z Θ h t ε : ℝ) : Prop where
  left : ∀ m : Mark x b, Layout false m.forced m.field m.tag Z Θ →
    tail x b h-ε ≤ (graphLaw false m hb).ev (step h)
  right : ∀ m : Mark x b, Layout true m.forced m.field m.tag Z Θ →
    (graphLaw true m hb).ev (step (h-t)) ≤ tail x b h+ε

variable {x b : ℕ → ℕ} {δ η ε : ℝ} {Z Θ : ℕ → ℝ}
theorem window (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (lo : 1/3 < δ) (hi : δ < 1) (z : ℝ) (gap : 0 < η) (ep : 0 < ε) :
    ∃ t > 0, ∀ᶠ i in atTop, ∀ hb : 3 ≤ b i, ∃ a ∈ Set.Icc z (z+η),
      Window (x:=x i) hb (Z i) (Θ i) a t ε := by
  have ee : 0 < ε/2 := by positivity
  obtain ⟨J,hj⟩ := exists_nat_gt (1/(ε/2))
  have jp : 0 < (J:ℝ) := lt_trans (by positivity) hj
  let t := η/(5*J)
  have tp : 0 < t := by unfold t; positivity
  let u (j : ℕ) := z+5*j*t
  have bnd : u J = z+η := by unfold u t; field_simp
  have ev (c : ℝ) := (eventually_all_finset (range J)).mpr fun j _ =>
    compare_laws h hz he lo hi (u j+c*t) tp ee
  refine ⟨t,tp,?_⟩
  filter_upwards [ev 4,ev 1,hz.pos,he.pos] with i av bv zp θp hb
  let P := graphLaw false (plain (x i) (b i)) hb
  obtain ⟨j,jl,bd⟩ := small_drop P u ((div_lt_iff₀ ee).mp hj)
  let a := u j+3*t
  have bot : z ≤ u j := le_add_of_nonneg_right (by positivity)
  have top : a ≤ u (j+1) := by unfold a u; push_cast; linarith
  have up : u (j+1) ≤ u J := by
    unfold u
    gcongr
    exact jl
  have low : u j ≤ a := le_add_of_nonneg_right (by positivity)
  have ph := plain_layout (x i) hb zp.le θp.le
  have jq := mem_range.mpr jl
  refine ⟨a,⟨bot.trans low,top.trans (up.trans_eq bnd)⟩,?_,?_⟩
  · intro m hm
    have q := av j jq false false _ _ hb ph hm
    rw [show u j+4*t+t = u (j+1) by unfold u; push_cast; ring,
      show u j+4*t-t = a by unfold a;ring] at q
    rw [← plain_ev _ hb]
    have r := law_tail_anti P low
    change P.ev (step (u (j+1))) ≤ _ at q
    linarith only [q,bd,r]
  · intro m hm
    have q := bv j jq true false _ _ hb hm ph
    rw [show u j+1*t+t = a-t by unfold a;ring,show u j+1*t-t = u j by ring] at q
    rw [← plain_ev _ hb]
    have r := law_tail_anti P top
    change _ ≤ P.ev (step (u j))+_ at q
    linarith only [q,bd,r]

#print axioms window
end CountGate

end Response.Zigzag.Replica.FibreRepair
