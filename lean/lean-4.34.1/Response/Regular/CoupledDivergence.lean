module

public import Response.Regular.PlantedLog
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

/-- The finite form of Warning II (3) on the actual paired word space.
All remaining bounds concern the planted parameters. The weight and
support estimates for the arbitrary coupling are proved internally. -/
theorem coupled_divergence {p L u v B : ℝ}
    (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν)
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 0 < p) (small : Fintype.card C*p < 1) (ht : 3*p ≤ 1)
    (hl : 2 ≤ L) (hc : 1 ≤ B) (hv : 0 < v)
    (base : ∀ a : Labels C, v ≤ pairPort p a)
    (low : exp (-B) ≤ (q p (Fintype.card C))^2 * v^2)
    (cap : ∀ a : Option C,
      (∑ i : GoodWord C (d+1), starLaw p i.val*(if signal i.val = a then 1 else 0)) ≤ u) :
    let n : ℝ := ((d+1:ℕ):ℝ)
    let Q := q p (Fintype.card C)
    let K := tensor (C:=C) Q p
    let R := weightedSize (Fintype.card C) (d+1) p L u
    let r := fun a => ∑ b, H a b
    let μ₀ := fiber (centres (C:=C) (d:=d)) (pairedLaw p)
    (∀ a, pairPort p a ≤ 2*μ₀ a) → (∀ a, μ₀ a ≤ 2*pairPort p a) →
    ((4/v)*R*((4:ℕ):ℝ)*(n/2)*(520*(Q/(1-p)^2)^2) ≤ 1/2) →
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      n/2 * ∑ a, ∑ b, cost (H a b) (K a b*(pairPort p a*pairPort p b)) →
    (∑ a, cost (r a) (pairPort p a)) ≤
      544*(∑ a, cost (fiber centres ν a) (μ₀ a)) +
      (4/v)*R*((4:ℕ):ℝ)*n*(260*B)*(∑ a, ∑ b, (√(H a b)-√(K a b*(r a*r b)))^2) := by
  intro n Q K R r μ₀ one two thresh feasible
  have hn : 0 < n := by unfold n; positivity
  have lt : p < 1 := by linarith
  have hq : 0 < Q := by unfold Q q; nlinarith
  have nz : 1-p ≠ 0 := (sub_pos.mpr lt).ne'
  have full : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have ref := paired_positive hp small full
  let F := fun b (x : TwoWords C d) => move (centres x) b (wordMasks x)
  let W := fun b x => clipWeight L (ν x) (pairedLaw p x) (near (centres x) b)
  have hw (b x) : 0 ≤ W b x := (clip_dom hl (pos x) (ref x) _).1
  have wt (b) : (∑ x, W b x*(F b x)^2) ≤ R :=
    coupled_displacement hp small ht full hl ν pos c cap b
  have hr : 0 ≤ R := (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw (none,none) x) (sq_nonneg (F (none,none) x))).trans (wt _)
  have tab := table_pos law hn pos
  have kn (a b : Labels C) := tensor_range hp.le lt hq.le a b
  have law₀ := valid_ports fp hz nz hq.ne'
  exact port_divergence ν (pairedLaw p) F W (fun x => Finset.univ.image (mask (centres x)))
    r (pairPort p) (fiber centres ν) μ₀ pos ref hw
    (fun b x => (clip_dom hl (pos x) (ref x) _).2)
    (fun b x => (move_support (centres x) b (wordMasks x)).2) hr wt
    (fun x => (move_support (centres x) (none,none) (wordMasks x)).1)
    hv base (fun a => Finset.sum_nonneg fun b _ => tab _ _)
    (fun a => by unfold fiber; exact Finset.sum_nonneg fun x _ => by split; exact pos _; exact le_rfl)
    one two (displacement_difference fp hz nz hq.ne' ν H law)
    (table_unit law hn (coupling_sum c full)) (pair_unit hq.ne') H K hn.le hc tab
    (fun a b => (kn a b).1) (fun a b => (kn a b).2.1)
    (fun a b e => table_support law law₀ ref hn (by unfold K Q at e; rw [e,zero_mul]))
    (planted_log hp lt small full hc law pos c hv base low)
    feasible thresh

end Response.Regular
