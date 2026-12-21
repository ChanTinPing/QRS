module

public import ZigzagMenuStart
@[expose] public section

/-! Integer tests suffice inside the short segment. If the construction
uses up to r further colours, invert the positive test at χ-r-1. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt
variable {n a b r : ℕ} {K R w : ℝ} {G : Graph n}

theorem safe (hn : 0 < n) (ha : 50 ≤ a)
    (hR : 0 ≤ R) (hs : 4*R*(a:ℝ)^2 ≤ n) (hc : center n a ∈ segment n a)
    (hk : |K-center n a| ≤ R) : narrow n a K := by
  have hb : (50:ℝ) ≤ a := by exact_mod_cast ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := hc.1
  have hu := hc.2
  unfold Root.atGap at hl hu
  rw [div_le_iff₀ (by linarith)] at hl
  rw [le_div_iff₀ (by linarith)] at hu
  obtain ⟨hx,hy⟩ := abs_le.mp hk
  have hf : 4*R*(a:ℝ) ≤ center n a := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < a by positivity)
    linarith [(segment_narrow hn ha hc).1.pos]
  have hi : (n:ℝ) ≤ (a-2:ℝ)*K := by
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (a-2:ℝ) by linarith)]
  have hj : (a-4:ℝ)*K ≤ n := by
    linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ (a-4:ℝ) by linarith)]
  have hp : 0 < K := pos_of_mul_pos_right (hn'.trans_le hi) (by linarith)
  exact ⟨⟨ha,hp,by linarith,hi⟩,hj⟩

def Excludes (G : Graph n) (a b : ℕ) (R w : ℝ) :=
  ∀ k : ℕ, narrow n a k → |(k:ℝ)-center n a| ≤ R →
    chi G ≤ k → -w ≤ read a b k G

def Constructs (G : Graph n) (a b r : ℕ) (R w : ℝ) :=
  ∀ k : ℕ, narrow n a k → |(k:ℝ)-center n a| ≤ R →
    w < read a b k G → chi G ≤ k+r

theorem invert (hn : 0 < n) (ha : 50 ≤ a) (hn' : 4*a ≤ n)
    (hs : Mixed.steep n a) (hc : center n a ∈ segment n a)
    (hR : 4*R*(a:ℝ)^2 ≤ n) (hw : w < R/4) (hr : (r:ℝ)+2 ≤ R/2)
    (hg : G ∉ shocked n a b (R/4))
    (lo : Excludes G a b R w) (up : Constructs G a b r R w) :
    narrow n a (chi G) ∧ |read a b (chi G) G| ≤ w+((r:ℝ)+1)*Tilt.slope n a := by
  let c := center n a
  have hp : 0 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have h2 : 2 ≤ R/2 := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have ok := fun {x : ℝ} (h : |x-c| ≤ R) => safe hn ha hp hR hc h
  have hc' := (segment_narrow hn ha hc).1
  have hpos : 0 < c-R := (ok (x:=c-R) (abs_le.mpr ⟨by linarith,by linarith⟩)).1.pos
  let i := ⌊c-R/2⌋₊
  let j := ⌈c+R/2⌉₊
  have hi : (i:ℝ) ≤ c-R/2 := Nat.floor_le (by linarith)
  have hi' : c-R/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : c+R/2 ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : (j:ℝ) < c+R/2+1 := Nat.ceil_lt_add_one (by linarith)
  have hxi : |(i:ℝ)-c| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hxj : |(j:ℝ)-c| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : i < chi G := by
    by_contra! hle
    linarith only [left_score hc' (ok hxi).1 hs hp hg hi,lo i (ok hxi) hxi hle,hw]
  have hu : chi G ≤ j+r := up j (ok hxj) hxj
    (hw.trans_le (right_score hc' (ok hxj).1 hs hp hg hj))
  have hl' : (i:ℝ) < chi G := by exact_mod_cast hl
  have hu' : (chi G:ℝ) ≤ (j:ℝ)+r := by exact_mod_cast hu
  have hx : |(chi G:ℝ)-c| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hcG := ok hx
  refine ⟨hcG,abs_le.mpr ⟨?_,?_⟩⟩
  · have he := mul_nonneg (by positivity : 0 ≤ (r:ℝ)+1) (slope_nn n a)
    linarith only [he,lo _ hcG hx le_rfl]
  let k := chi G - (r+1)
  have hlarge : r+1 ≤ chi G := by exact_mod_cast (show (r:ℝ)+1 ≤ chi G by linarith)
  have he : (k:ℝ) = (chi G:ℝ)-((r:ℝ)+1) := by unfold k; rw [Nat.cast_sub hlarge]; norm_num
  have hxk : |(k:ℝ)-c| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hk : read a b k G ≤ w := by
    by_contra! hgt
    have := up k (ok hxk) hxk hgt
    unfold k at this
    omega
  have hdiff := (abs_le.mp (Tilt.lipschitz hcG.1 (ok hxk).1 hn' G)).2
  rw [he,sub_sub_cancel,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)+1)] at hdiff
  rw [he] at hk
  unfold read Menu.score at hk ⊢
  linarith only [hdiff,hk]

#print axioms invert
end Response.Zigzag.Replica.MenuAnchor
