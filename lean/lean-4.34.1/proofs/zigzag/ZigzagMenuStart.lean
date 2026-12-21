module

public import ZigzagMenuDrift
@[expose] public section

/-! Uniform room for the corrected score on the two sides of the
deterministic centre, with one exceptional graph event. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue
variable {u A B : ℕ → ℕ} {δ d : ℝ}

def read (a b : ℕ) {n : ℕ} (K : ℝ) (G : Graph n) :=
  Menu.score a b (price n a b) (offset n a b) K G

def shocked (n a b : ℕ) (R : ℝ) :=
  univ.filter (fun G : Graph n => R < |read a b (center n a) G|)

theorem shock_rare (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hd : 1/3 ≤ δ) (hd' : δ < 1) (hr : max δ (1-δ) < d) :
    rare (u:=u) fun i => shocked (u i) (A i) (B i) ((u i:ℝ)^d/4) := by
  let c := (d-δ)/2
  have hc : 0 < c := by unfold c; linarith [(max_lt_iff.mp hr).1]
  have he := price_order h hb hd hd'.le
  have hw := ((OrderAt.base h.large).power d).div
    (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8))
  rw [mul_one,sub_zero] at hw
  have hs := (((Sampling.power_exp h.large c).mul h.amount).add
    ((he.nat 2).mul hb.amount) h.large).smaller hw h.large (by
      rw [max_lt_iff]
      push_cast
      unfold c
      constructor <;> linarith [(max_lt_iff.mp hr).1,(max_lt_iff.mp hr).2])
  have hk := center_narrow h hd hd'.le
  have hl := Menu.concentrates h hb hd' he (hk.mono fun _ hi => hi.1) hw
    (by unfold zig; linarith [le_max_left δ (1-δ)]) (fun i => offset (u i) (A i) (B i))
  refine rare.sub hl ?_
  filter_upwards [center_spec h hd hd'.le,hk,he.pos,hs,Sampling.ceiling_log h hc,
    h.amount.pos] with i hi hi' ep hs' hc' hp G hg
  have hu := (center_bound hi'.1 hi.2 ep.le).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hc' hp.le) _)
  have ht := (mem_filter.mp hg).2
  unfold read at ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hh := abs_sub_abs_le_abs_sub
    (Menu.score (A i) (B i) (price (u i) (A i) (B i)) (offset (u i) (A i) (B i))
      (center (u i) (A i)) G)
    (Menu.center (u i) (A i) (B i) (price (u i) (A i) (B i))
      (offset (u i) (A i) (B i)) (center (u i) (A i)))
  linarith only [hh,ht,hu,hs']

variable {n a b : ℕ} {K L R : ℝ} {G : Graph n}

theorem read_rise (hk : Bracket n a K) (hl : Bracket n a L) (hs : Mixed.steep n a)
    (he : K ≤ L) (G : Graph n) (b : ℕ) :
    L-K ≤ read a b L G - read a b K G := by
  unfold read Menu.score
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact Mixed.rise hk hl hs he G

theorem right_score (hc : Bracket n a (center n a)) (hk : Bracket n a K)
    (hs : Mixed.steep n a) (hR : 0 ≤ R) (hg : G ∉ shocked n a b (R/4))
    (hr : center n a + R/2 ≤ K) : R/4 ≤ read a b K G := by
  have h : |read a b (center n a) G| ≤ R/4 := not_lt.mp fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
  linarith [(abs_le.mp h).1,read_rise hc hk hs (by linarith) G b]

theorem left_score (hc : Bracket n a (center n a)) (hk : Bracket n a K)
    (hs : Mixed.steep n a) (hR : 0 ≤ R) (hg : G ∉ shocked n a b (R/4))
    (hr : K ≤ center n a - R/2) : read a b K G ≤ -(R/4) := by
  have h : |read a b (center n a) G| ≤ R/4 := not_lt.mp fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
  linarith [(abs_le.mp h).2,read_rise hk hc hs (by linarith) G b]

#print axioms shock_rare
end Response.Zigzag.Replica.MenuAnchor
