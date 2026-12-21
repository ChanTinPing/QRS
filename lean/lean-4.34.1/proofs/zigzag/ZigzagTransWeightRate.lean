module

public import ZigzagTransEnvelope
@[expose] public section

/-! Uniform transition rates for all choices of the residue and
profile on the same typical event. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

open Filter
variable {u a : ℕ → ℕ}

theorem finish_rate (h : Peak u a (4/3)) :
    OrderAt u (fun i => finishBound (u i) (a i)) (-0.03) := by
  have hn := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have y := OrderAt.fixed h.large zero_lt_one
  have p := h.small.div (hn.div c)
  have s := hn.power 1.35
  have d := hn.power 0.38
  have M := (hn.power 0.4).div c
  have x := (((s.mul (p.nat 2)).add ((c.mul d).mul p) h.large).add (y.div M) h.large)
  have z := (s.mul ((s.mul (p.nat 4)).add ((c.mul d).mul (p.nat 3)) h.large)).add
    ((s.mul (p.nat 2)).div M) h.large
  have rate := ((c.mul (hn.power 0.37)).mul x).add (hn.mul z) h.large
  convert rate using 1 <;> first | rfl | norm_num [max_def]

theorem loss_rate (h : Peak u a (4/3)) :
    OrderAt u (fun i => lossBound (u i) (a i)) (-0.02) := by
  have hn := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have s := hn.mul (h.small.nat 2)
  have L := (hn.power 1.35).mul (c.mul s)
  have d := ((c.mul (hn.power 0.38)).mul (c.mul s)).add
    ((hn.power 1.35).mul (h.small.nat 2)) h.large
  have p := (OrderAt.fixed h.large zero_lt_one).div ((hn.div c).nat 2)
  have rate := (((L.mul p).div (hn.power 0.37)).add ((L.mul d).mul (p.nat 2))
    h.large).add (L.mul (p.nat 2)) h.large
  convert rate using 1 <;> first | rfl | norm_num [max_def]

theorem wide (h : Peak u a (4/3)) : ∀ᶠ i in atTop, Wide (u i) := by
  have hn := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have q := hn.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<4))
  have lo := c.smaller (hn.power 0.4) h.large (by norm_num)
  have m := (c.mul (hn.power 0.37)).smaller q h.large (by norm_num)
  have k := ((hn.power 0.45).add (c.mul (hn.power 0.4)) h.large).smaller q h.large
    (by norm_num [max_def])
  filter_upwards [h.lt,lo,m,k] with i hi hl hm hk
  exact ⟨by omega,hl.le,hm.le,hk.le⟩

theorem normalizer_lower (p : Placement V P H b k) (w : Wide n)
    (hf : finishBound n b ≤ tolerance n) (hl : lossBound n b ≤ tolerance n)
    (he : tolerance n ≤ 1) :
    (1-2*tolerance n) * V.card.factorial * exp (mean V P H) ≤
      weightSum V P H (holeLimit n) := by
  have hr : 2*pinLimit n < V.card := by
    have h1 := (pin_upper n).trans w.room
    have h2 : (0:ℝ) < n := Nat.cast_pos.mpr w.large
    exact_mod_cast (show ((2*pinLimit n:ℕ):ℝ) < V.card by linarith [p.wide])
  have hm : 0 < holeLimit n := Nat.cast_pos (α := ℝ) |>.mp (by linarith [hole_lower w,w.lower])
  exact weight_lower p.part p.sub p.degree (by unfold maxDegree; positivity) hr hm he
    (fun _ hs => (finish_le w p hs).trans hf) ((loss_le w p).trans hl)

theorem normalizer_window (h : Peak u a (4/3)) :
    ∀ᶠ i in atTop, ∀ (V : Block (u i)) (P : Finset (Block (u i))) (H : ER.Edges (u i)) (k : ℕ),
      Placement V P H (a i) k →
      (1-2*tolerance (u i)) * V.card.factorial * exp (mean V P H) ≤
        weightSum V P H (holeLimit (u i)) := by
  have e := (OrderAt.base h.large).power (-0.01)
  have hf := (finish_rate h).smaller e h.large (by norm_num)
  have hl := (loss_rate h).smaller e h.large (by norm_num)
  have he := e.smaller (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num)
  filter_upwards [wide h,hf,hl,he] with i w f l e
  exact fun _ _ _ _ p => normalizer_lower p w f.le l.le e.le
#print axioms normalizer_window

end Response.Zigzag.Replica.FibreRepair.Transition
end
