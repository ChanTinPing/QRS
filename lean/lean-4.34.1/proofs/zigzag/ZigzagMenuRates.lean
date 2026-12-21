module

public import ZigzagMenuGap
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

structure Rates (n a b : ℕ) (D w : ℝ) : Prop where
  pos : 0 < n
  base : 0 < expected n b
  price_pos : 0 < price n a b
  price_le : price n a b ≤ 1
  segment : narrow n a (center n a)
  small : 1000*D*a+b ≤ n
  mean : shrink n a b D ≤ 1/2
  shift : adjust a D ≤ price n a b * expected n b
  cube : 3*price n a b^3*expected n b ≤ w
  error : 6*price n a b*adjust a D + 2*price n a b^2*expected n b*shrink n a b D ≤ w

theorem rates (h : Peak u A δ) (hb : Peak u B (1+δ)) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1)
    (hr : max δ (1-δ) < d) (hd1 : d < 1) (hw : d-δ < w) :
    ∀ᶠ i in atTop, Rates (u i) (A i) (B i) ((u i:ℝ)^d) ((u i:ℝ)^w) := by
  have hd0 : 0 < d := by linarith [(max_lt_iff.mp hr).1]
  have hn := OrderAt.base h.large
  have hD : OrderAt u (fun i => (u i:ℝ)^d) d := by simpa using hn.power d
  have hp := price_order h hb hd hd'
  have h1 := OrderAt.fixed h.large zero_lt_one
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have h3 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)
  have ht := OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)
  have ha : OrderAt u (fun i => adjust (A i) ((u i:ℝ)^d)) d := by
    simpa only [adjust,max_self,mul_zero,zero_add,max_eq_right hd0.le] using
      (h.small.nat 2).add ((h.small.add h1 h.large).mul (h3.mul hD)) h.large
  have hs : OrderAt u (fun i => shrink (u i) (A i) (B i) ((u i:ℝ)^d)) (d-1) := by
    simpa only [shrink,add_zero,zero_add,max_eq_left hd0.le] using
      (hb.small.mul ((hD.mul h.small).add hb.small h.large)).div hn
  have he := (((ht.mul hD).mul h.small).add hb.small h.large).smaller hn h.large
    (by rw [max_lt_iff];constructor <;> linarith)
  have hc := ((h3.mul (hp.nat 3)).mul hb.amount).smaller (hn.power w) h.large
    (by norm_num; linarith [(max_lt_iff.mp hr).2])
  have hm := (((h2.mul (hp.nat 2)).mul hb.amount).mul hs)
  have hf := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ)<6)).mul hp).mul ha).add hm h.large).smaller
    (hn.power w) h.large (by rw [max_lt_iff];norm_num;constructor <;> linarith)
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),hb.amount.pos,hp.pos,
    hp.smaller h1 h.large (by linarith),center_narrow h hd hd',he,
    hs.smaller (h1.div h2) h.large (by linarith),ha.smaller (hp.mul hb.amount) h.large
      (by linarith),hc,hf] with i hn' hb' hp' h1' h' he' hs' ha' hc' hf'
  exact ⟨hn',hb',hp',h1'.le,h',he'.le,hs'.le,ha'.le,hc'.le,hf'.le⟩

#print axioms rates
end Response.Zigzag.Replica.MenuAnchor
