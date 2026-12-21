module

public import ZigzagMenuRead
public import ZigzagRepairNextHighPrepared
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

theorem picked {s t : ℕ} (hh : (batch G a 0 (s,t)).Nonempty) :
    s ≤ count a G ∧ t = 0 := by
  obtain ⟨P,hP⟩ := hh
  obtain ⟨h₁,h₂⟩ := mem_batch.mp hP
  have hu := mem_menu h₁
  have ht := hu.2.2.2.2.2.1
  have hs : P.1 ⊆ seen G a := hu.1.trans (filter_subset _ _)
  rw [counts,Prod.mk.injEq] at h₂
  exact ⟨h₂.1 ▸ card_le_card hs,by omega⟩

set_option maxHeartbeats 800000 in
theorem prepare_high {W : ℝ} (h : Frame n a b δ D w) (hab : a = b+1)
    (hk : narrow n a k) (hr : |(k:ℝ)-center n a| ≤ D)
    (hs : (count a G:ℝ) ≤ D) (ht : ¬Profile.tooMany a G) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (hp : G ∉ Large.expunge n a 0 w) (hm : W+4*w+1 ≤ Tilt.F a k G + bump n a b) :
    ∃ q, (batch G a 0 q).Nonempty ∧ Profile.HighPrepared G a k q W := by
  have he : mixed a 0 k G - value (mix a k 0 G) (Large.robust G a) < w :=
    lt_of_not_ge fun he => hp (mem_filter.mpr ⟨mem_univ _,k,hk,he⟩)
  rw [Root.empty_mix] at he
  have hv : F a k G - w < value (mix a k 0 G) (Large.robust G a) := by linarith only [he]
  obtain ⟨⟨s,t⟩,hh,hu⟩ := heavy_batch hk (by simp) hv
  obtain ⟨hs',rfl⟩ := picked hh
  have hs'' := (Nat.cast_le.mpr hs').trans hs
  have hd := dimensions (by simp) hk hh
  have hd' := removal (by simp) hk hh hd
  have hj := h.cost.many _ hd.many
  obtain ⟨f,hf,hT⟩ := templates hd hj G 0
  have hf' := h.toRates.compare hk hr hs'' hd hf
  have hk' : k ≤ n := by
    have ha : (50:ℝ) ≤ a := by exact_mod_cast hd.big
    exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [hk.1.low,hk.1.pos,ha])
  have hj' : colors k (s,0) ≤ k := by have := hd.fit; omega
  have hx := hd'.bounds.2.1
  have hx' : n ≤ 2 * sites n a (s,0) := by
    exact_mod_cast (show (n:ℝ) ≤ 2*sites n a (s,0) by
      linarith only [hd'.bounds.2.2.1,Nat.cast_nonneg (α:=ℝ) (sites n a (s,0))])
  have hl := h.cost.penalty hd.big hk' hj' hd.positive
  have he' := batch_margin hd (show LargeType G a 0 k (F a k G-w) (s,0) from ⟨hh,hu⟩) hj hf
  have hb := h.toRates.adjusted
  rw [tilt,mul_pow,sq_sqrt h.base.le] at hb
  have hM : topPoissonMean (sites n a (s,0)) (f (a-1)) b/2 + W ≤
      log ((batch G a 0 (s,0)).card:ℝ) + logMass a (sites n a (s,0)) f := by
    linarith only [hm,hw,hb,he',hl,(abs_le.mp hf').2]
  have hlog := selection_cost hh hd' (not_lt.mp ht)
  have hm' : -0.008*(sites n a (s,0):ℝ) ≤ logMass a (sites n a (s,0)) f := by
    have hn : 0 ≤ topPoissonMean (sites n a (s,0)) (f (a-1)) b := by
      unfold topPoissonMean; positivity
    linarith only [hlog,hM,hW,hn,Nat.cast_nonneg (α:=ℝ) (sites n a (s,0))]
  refine ⟨_,hh,f,hf,hj,?_⟩
  intro T h₁
  obtain ⟨P,hP,hF⟩ := hT T h₁
  have h₂ := sizes_of_batch h₁
  have h₃ : Shape a (left T.1 T.2).card (colors k (s,0)) (saddle n a k (s,0)) f :=
    h₂.symm ▸ hf
  have h₄ := block_shape hP hd.big (hj'.trans hk') h.cost.pow hd.upper h₃ hF
  refine ⟨P,hP,hF,h₄,?_,?_⟩
  · exact Profile.assemble (by rw [h₂];exact h.cost.scale _ hx' hx)
      (by rw [h₂];exact h.params hk hr hs'' hd') hd.positive
      (by rw [h₂];exact hd.nonempty) (by rw [h₂];exact hd.optimum) h₃
      (h.cost.enough hd.big hd.many) (by rw [h₂];exact hm') hP hF h₄
  subst a
  rw [Nat.succ_sub_one,exact_mass hP hF,h₂]
  exact hM

#print axioms prepare_high
end Response.Zigzag.Replica.MenuAnchor
