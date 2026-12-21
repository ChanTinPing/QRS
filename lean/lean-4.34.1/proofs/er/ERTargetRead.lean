module

public import ERTargetOrder
public import ERPrefixPrice
@[expose] public section

/-! The iid comparison target is the unconditioned public experiment.
Only an infeasible order can cause different fallbacks, and every
order on the two bands is feasible. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool Response.Observation
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem target_prefix {n h t : ℕ} [Nonempty A] [Nonempty (Slots (n*B l))]
    (hr : Function.Involutive rev) (sym : ∀ s, supply hd π (rev s) = supply hd π s)
    (hn : 0 < n) (hm : 0 < n*B l-h) {r : ℝ} (hr₀ : 0 ≤ r)
    (room : ∀ s, 2*r + 2*B l ≤
      (2*(n*B l:ℝ)-2*((n*B l-h:ℕ):ℝ)) * (marginal hd π).w s)
    {c : ℝ} (hc : 0 ≤ c) (F : FullLog l A n t → ℝ) (hf : IsShort fullCode c F) :
    avg (inventory hd π n) (fun x =>
      avg (iid (marginal hd π) (Fin (n*B l-h))) (fun a =>
        orderRead hr (labels x) a (publicRead F x))) ≤
      avg (withPins (tag hd l) (starStage hd π rev h) (publicPins hd π rev h) n t)
        (fun o => F (displayLog o)) +
      exposure A l n (n*B l-h) r * (Fintype.card (Digits l A n t)*c) := by
  let G : History l A k n h → Prop := bands hd π rev r
  have fits (w : History l A k n h) (hw : G w) :
      Nonempty (BlankOrder rev (labels w.1) w.2) := by
    apply (Pairing.has_attachment _ _).mpr
    intro a
    exact (Nat.le_add_right _ _).trans (bands_buffer hd π rev hw room a)
  let q : Probe.Law (History l A k n h) := originalPrefix hd π h n
  let T (w : History l A k n h) := orderRead hr (labels w.1) w.2 (publicRead F w.1)
  let R (w : History l A k n h) := avg (pinKernel rev h n t w) (fun o => F (displayLog o))
  let C : ℝ := Fintype.card (Digits l A n t) * c
  have bound : avg q T ≤ avg q (fun w => R w + (if G w then 0 else 1) * C) :=
    Probe.mono q (fun w => order_display hr w (G w) (fits w) hc F hf)
  rw [Probe.add,scale_right,← bad_avg] at bound
  have low : bad q G ≤ exposure A l n (n*B l-h) r := bands_bad hd π rev hr sym hn hm hr₀
  have hbound : avg q T ≤ avg q R + exposure A l n (n*B l-h) r * C :=
    bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right low (by dsimp [C]; positivity)))
  have htarget : avg q T = avg (inventory hd π n) (fun x =>
      avg (iid (marginal hd π) (Fin (n*B l-h))) (fun a =>
        orderRead hr (labels x) a (publicRead F x))) := by
    simp only [q,T,originalPrefix,prefixLaw,avg_mix,avg_push]
  have hpins : avg q R = avg (withPins (tag hd l) (starStage hd π rev h)
      (publicPins hd π rev h) n t) (fun o => F (displayLog o)) := by
    calc
      avg q R = avg (SATGraph.mix q (pinKernel rev h n t)) (fun o => F (displayLog o)) :=
        (SATGraph.avg_mix q (pinKernel rev h n t) (fun o => F (displayLog o))).symm
      _ = _ := congrArg (fun P => avg P (fun o => F (displayLog o)))
        (pinned_view hd π rev h n t)
  rw [htarget,hpins] at hbound
  exact hbound

theorem target_read {i n t : ℕ} [Nonempty A] [Nonempty (Slots ((n+1)*B l))]
    (lo : start (B l) (earlyPairs l i) ≤ n) (b : LateRow hd π rev i n)
    {c : ℝ} (hc : 0 ≤ c) (F : FullLog l A (n+1) t → ℝ) (hf : IsShort fullCode c F) :
    avg (inventory hd π (n+1)) (fun x =>
      avg (iid (marginal hd π) (Fin (n*B l-hiddenPairs l i-B l) ⊕ Fin (2*B l)))
        (fun a => orderRead b.invol (labels x) a (publicRead F x))) ≤
      avg (withPins (tag hd l) (starStage hd π rev (hiddenPairs l i))
        (publicPins hd π rev (hiddenPairs l i)) (n+1) t) (fun o => F (displayLog o)) +
      exposure A l (n+1) ((n+1)*B l-hiddenPairs l i) (radius i) *
        (Fintype.card (Digits l A (n+1) t)*c) := by
  have len := suffix_size lo
  have add : (n+1)*B l-hiddenPairs l i = (n*B l-hiddenPairs l i)+B l := by
    rw [Nat.add_mul,one_mul]
    omega
  have room (s : A) : 2*radius i + 2*B l ≤
      (2*(((n+1:ℕ):ℝ)*B l)-2*(((n+1)*B l-hiddenPairs l i:ℕ):ℝ))*(marginal hd π).w s := by
    rw [add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    convert b.room s using 1
    ring
  have hm : 0 < (n+1)*B l-hiddenPairs l i := by omega
  let e : (Fin (n*B l-hiddenPairs l i-B l) ⊕ Fin (2*B l)) ≃
      Fin ((n+1)*B l-hiddenPairs l i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  refine le_trans ?_ (target_prefix hd π rev b.invol b.sym (Nat.succ_pos n) hm
    b.radius room hc F hf)
  exact Probe.mono _ fun x => (iid_order_reindex e (marginal hd π) b.invol
    (labels x) (publicRead F x)).le

#print axioms target_read
end Response.ERLower.Macro
