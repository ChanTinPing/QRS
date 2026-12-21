module

public import ERNoiseCost
public import ERNoiseStage
@[expose] public section

/-! Common-noise comparison for actual addition, uniformly in the
stage and in every role-blind short test of the graph and the words. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem noise_compare (hr : Function.Involutive rev)
    (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (pos : ∀ a, 0 < supply hd π a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
    ∀ F : Input l A k (n+1) → Graph (Slots ((n+1)*B l)) → ℝ,
      (∀ x, ShortGraph (clipScale i) (F x)) →
      let m := n*B l-hiddenPairs l i-B l
      avg (inventory hd π (n+1)) (fun x => avg (Probe.uniform (Fin (n+1))) (fun j =>
        avg (iid (marginal hd π) (Fin m)) (fun r =>
          orderRead hr (labels x) (Sum.elim r (starTags (x j).2)) (F x)))) ≤
        avg (inventory hd π (n+1)) (fun x =>
          avg (iid (marginal hd π) (Fin m ⊕ Fin (2*B l))) (fun r =>
            orderRead hr (labels x) r (F x))) + ε := by
  filter_upwards [noise_smoothing (marginal hd π) pos l,noise_room (marginal hd π) pos l,
    exposure_uniform hd A l,clip_top.eventually (eventually_ge_atTop (1:ℝ)),
    (noiseCost_limit d A l).eventually (gt_mem_nhds he)] with i smooth room rare one small
  intro n lo hi F short
  let m := n*B l-hiddenPairs l i-B l
  have hm : 0 < m := Nat.sub_pos_of_lt (suffix_size lo)
  have hc : 0 < clipScale i := by linarith
  have sub : m ≤ (n+1)*B l := by
    rw [Nat.add_mul,one_mul]
    unfold m
    omega
  have bound := noise_stage hd π rev hr sym pos hm hc.le (inv_pos.mpr hc).le
    (by unfold radius; positivity : 0 ≤ radius i) (smooth n lo) (room n lo) F short
  refine bound.trans (add_le_add le_rfl (le_trans ?_ (le_of_lt small)))
  exact add_le_add (add_le_add (noise_first A lo one) le_rfl)
    (noise_last hd A hi one (rare (n+1) m hi sub (Nat.succ_pos n) hm))

#print axioms noise_compare
end Response.ERLower.Macro
