module

public import Response.Cube.Kernel
@[expose] public section

noncomputable section
namespace Response.Cube

def blend (a u v : ℝ) := a*u + (1-a)*v

/-- Two simultaneous conditional evaluations. The indices give real and
ideal positive probabilities, a pathwise disagreement budget, and the
ideal probability of exceeding the work cap. A branch may depend on
every earlier answer. A common random refinement uses a = b.
The discard constructor pays for both positive answers on a bad test. -/
inductive Comparison : ℝ → ℝ → ℝ → ℝ → Prop where
  | exactLeaf {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : Comparison x x 0 0
  | overrun {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
      (hy : 0 ≤ y) (hy' : y ≤ 1) : Comparison x y 0 1
  | weaken {x y r s z} (hr : r ≤ s) (h : Comparison x y r z) : Comparison x y s z
  | query {x y u v r z w : ℝ} (a b : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
      (pos : Comparison x y r z) (neg : Comparison u v r w) :
      Comparison (blend a x u) (blend b y v) (|a-b|+r) (blend b z w)
  | discard {u v r w : ℝ} (a b x y : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
      (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
      (neg : Comparison u v r w) :
      Comparison (blend a x u) (blend b y v) (a+b+r) ((1-b)*w)

private theorem blend_range {x u a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ blend a x u ∧ blend a x u ≤ 1 := by
  unfold blend
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha') hu,
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hu')]

private theorem shift {a b t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    (a-b)*t ≤ |a-b| := by
  rw [← one_mul |a-b|]
  by_cases h : 0 ≤ a-b
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith

theorem comparison_bounds {x y r z : ℝ} (h : Comparison x y r z) :
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ r ∧ |x-y| ≤ r+z := by
  induction h with
  | exactLeaf h h' => simp [h,h']
  | overrun hx hx' hy hy' =>
    exact ⟨hx,hx',hy,hy',le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  | weaken hr _ ih =>
    exact ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2.1.trans hr,
      ih.2.2.2.2.2.trans (by linarith)⟩
  | @query x y u v r z w a b ha ha' hb hb' _ _ ih ik =>
    obtain ⟨hx,hx',hy,hy',hr,hp⟩ := ih
    obtain ⟨hu,hu',hv,hv',_,hn⟩ := ik
    obtain ⟨ax,bx⟩ := blend_range ha ha' hx hx' hu hu'
    obtain ⟨ay,by'⟩ := blend_range hb hb' hy hy' hv hv'
    refine ⟨ax,bx,ay,by',by positivity,?_⟩
    obtain ⟨p1,p2⟩ := abs_le.mp hp
    obtain ⟨n1,n2⟩ := abs_le.mp hn
    unfold blend
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left p1 hb,
        mul_le_mul_of_nonneg_left n1 (sub_nonneg.mpr hb'),
        shift (a:=a) (b:=b) (t:=u-x) (by linarith) (by linarith)]
    · linarith only [mul_le_mul_of_nonneg_left p2 hb,
        mul_le_mul_of_nonneg_left n2 (sub_nonneg.mpr hb'),
        shift (a:=a) (b:=b) (t:=x-u) (by linarith) (by linarith)]
  | @discard u v r w a b x y ha ha' hb hb' hx hx' hy hy' _ ik =>
    obtain ⟨hu,hu',hv,hv',hr,hn⟩ := ik
    obtain ⟨ax,bx⟩ := blend_range ha ha' hx hx' hu hu'
    obtain ⟨ay,by'⟩ := blend_range hb hb' hy hy' hv hv'
    refine ⟨ax,bx,ay,by',by positivity,?_⟩
    obtain ⟨n1,n2⟩ := abs_le.mp hn
    unfold blend
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left n1 (sub_nonneg.mpr hb'),
        mul_nonneg hb hr, mul_le_mul_of_nonneg_left (show u-x ≤ 1 by linarith) ha,
        mul_le_mul_of_nonneg_left (show y-u ≤ 1 by linarith) hb]
    · linarith only [mul_le_mul_of_nonneg_left n2 (sub_nonneg.mpr hb'),
        mul_nonneg hb hr, mul_le_mul_of_nonneg_left (show x-u ≤ 1 by linarith) ha,
        mul_le_mul_of_nonneg_left (show u-y ≤ 1 by linarith) hb]

open Finset
variable {α : Type} [DecidableEq α] {τ : ℝ} {s : Finset α} {P : Law α}

def actual (P : Law α) (C : Finset (Finset α)) (W : Finset α) :=
  P (demand W (negative C)) / P (negative C)

def contact (τ : ℝ) (C : Finset (Finset α)) (W : Finset α) :=
  ∑ U ∈ C with ¬ Disjoint U W, τ^(U \ W).card

theorem cost (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (C : Finset (Finset α)) (hc : ∀ U ∈ C, U ⊆ s)
    (hp : 0 < P (negative C)) :
    |actual P C W - τ^W.card| ≤ τ^W.card * contact τ C W := by
  obtain ⟨l,u⟩ := negative_tests h ht hu W hw C hc hp
  unfold actual contact
  rw [abs_of_nonpos (sub_nonpos.mpr u)]
  linarith only [l]

theorem safe_step (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (C : Finset (Finset α)) (hc : ∀ U ∈ C, U ⊆ s)
    (hp : 0 < P (negative C)) {x y u v r z w : ℝ}
    (pos : Comparison x y r z) (neg : Comparison u v r w) :
    Comparison (blend (actual P C W) x u) (blend (τ^W.card) y v)
      (τ^W.card * contact τ C W + r) (blend (τ^W.card) z w) := by
  have b := pow_le_one₀ ht hu (n := W.card)
  have a : 0 ≤ actual P C W := div_nonneg (law_nonneg h ht hu _) hp.le
  have a' : actual P C W ≤ 1 := (negative_tests h ht hu W hw C hc hp).2.trans b
  exact Comparison.weaken (add_le_add_left (cost h ht hu W hw C hc hp) _)
    (Comparison.query _ _ a a' (pow_nonneg ht _) b pos neg)

/-- Combine the root activation test with the active comparison.
One quarter of relative slack is allocated to each of the two stages. -/
theorem trial_hazard (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (h2 : W.card = 2)
    (C : Finset (Finset α)) (hc : ∀ U ∈ C, U ⊆ s)
    (hp : 0 < P (negative C)) (hl : contact τ C W ≤ 1/4)
    {x b r z : ℝ} (hy : Comparison x (b^2) r z) (he : r+z ≤ b^2/4) :
    (τ*b)^2/2 ≤ actual P C W * x ∧ actual P C W ≤ τ^2 := by
  obtain ⟨l,u⟩ := negative_tests h ht hu W hw C hc hp
  rw [h2] at l u
  refine ⟨?_,u⟩
  have ll : τ^2 * (3/4) ≤ actual P C W :=
    le_trans (mul_le_mul_of_nonneg_left (show (3:ℝ)/4 ≤ 1-contact τ C W by linarith)
      (sq_nonneg τ)) l
  obtain ⟨hx,_,_,_,_,hd⟩ := comparison_bounds hy
  have l2 : b^2 * (3/4) ≤ x := by linarith [(abs_le.mp hd).1]
  have mul := mul_le_mul ll l2 (by positivity) (le_trans (by positivity) ll)
  nlinarith [sq_nonneg (τ*b)]

end Response.Cube
