module

public import ZigzagMenuPass
public import ZigzagMenuMiddle
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

open Replica.Profile

def Certified (u B : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → rare (u:=u) fun i =>
    univ.filter (fun G : Graph (u i) => ¬ Qualified G (B i) ε)

theorem critical_above {M : ℕ → ℕ} (h : Peak u B (4/3))
    (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i) (cert : Certified u B) :
    Root.Above u B M (4/3) := by
  let bad (i : ℕ) (ε : ℝ) := univ.filter (fun G : Graph (u i) => ¬ Qualified G (B i) ε)
  obtain ⟨e,he,hep,hs⟩ := Response.Zigzag.slow
    (fun i ε => Witness.LowSetup (u i) (B i) 0.22 0.25 ε ∧
      Witness.LowSetup (u i) (B i) 0.22 0.5 ε ∧ fraction (bad i ε) ≤ ε)
    (fun ε hp => (Witness.low_setup h le_rfl (by norm_num) (by norm_num)
      (by norm_num) hp).and ((Witness.low_setup h le_rfl (by norm_num)
        (by norm_num) (by norm_num) hp).and
      (((cert ε hp).eventually (gt_mem_nhds hp)).mono fun _ hh => hh.le)))
  have hrare : rare (u:=u) (fun i => bad i (e i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => fraction_nonneg _) (hs.mono fun _ ht => ht.2.2)
  have he' := he.const_mul 8
  rw [mul_zero] at he'
  have hn := OrderAt.base h.large
  have hu := ((OrderAt.fixed h.large zero_lt_one).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (hn.power 0.21)) h.large).smaller
    (hn.power 0.22) h.large (by norm_num)
  have hg := ((hn.power 0.4).add (hn.power 0.25) h.large).smaller (hn.power 0.5) h.large
    (by norm_num)
  refine above_prepared (R:=fun _ => 0) (v:=0.25) h (by norm_num) le_rfl hm (by norm_num)
    (by norm_num) (Eventually.of_forall fun _ => by simp only [Nat.cast_zero];positivity) he'
    (Eventually.of_forall fun i => mul_nonneg (by norm_num) (hep i).le)
    _ (hrare.add (Distance.exceptional_rare h le_rfl)) ?_
  filter_upwards [hs,tiny_layer h hm,hu,hg] with i hi hm' hu' hg' G hG
  rw [mem_union,not_or] at hG
  have hq : Qualified G (B i) (e i) := by
    by_contra hh
    exact hG.1 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  exact pass hi.1 hi.2.1 hu'.le hg'.le hq hm' hG.2

theorem from_transition (cert : ∀ u B : ℕ → ℕ, Peak u B (4/3) → Certified u B) :
    Conjecture10 := by
  apply of_two _ MenuAnchor.comparison_all
  apply above_comparison
  intro u hu ht
  have hp := peak_previous hu ht
  rw [show (1:ℝ)+1/3 = 4/3 by norm_num] at hp ⊢
  exact critical_above hp (Root.layer_fit u _) (cert _ _ hp)

#print axioms critical_above
#print axioms from_transition
end Response.Zigzag.Replica.FibreRepair.Transition
