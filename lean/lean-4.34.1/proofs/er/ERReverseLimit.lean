module

public import ERReverseChoice
@[expose] public section

/-! Uniform reverse-information suppression for calibrated fixed
reports, with one explicit bound for all cutoffs and depths. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))
open Filter
open scoped Topology

theorem representative_avg (hs : Stationary hk H.ν H.U hd H.build) (z : H.J)
    (hz : ∀ i, 0 < halfMass hk H (z,i)) :
    avg (priorTag hd hk H) (fun a =>
      variation Γ (priorTag hd hk H) a (representative hd hk H hs z hz a)) ≤
      totalCharge hd hk H Γ (Gauge.root _) + 2 * colourTotal hd hk H Γ := by
  refine (sum_le_sum (s:=univ) (fun a _ => representative_cost hd hk H Γ hs z hz a)).trans ?_
  rw [← together_sum]
  let e := fun a : Letters hd hk H => a.val
  have cmp := sum_le_sum_of_subset_of_nonneg (f:=together hd hk H Γ)
    (subset_univ (univ.image e)) (fun a _ _ => together_nn hd hk H Γ a)
  rw [sum_image (show Set.InjOn e ↑(univ : Finset (Letters hd hk H)) from fun _ _ _ _ eq => Subtype.ext eq)] at cmp
  exact cmp

variable {P : ER.Law} (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l)

local notation "Hist" D:max => tree hk hd P l D
local notation "Al" D:max => Letters hd hk (Hist D)
local notation "LawAt" D:max => priorTag hd hk (Hist D)
local notation "Update" D:max => macroUpdate hd (actual hd hk (Hist D)) (reflectTag hd hk (Hist D))


include fixed win small cut in
theorem reverse_bound (D : ℕ) (Γ : Channel (Al D)) (fallback : Posterior (Al D))
    (cal : Calibrated Γ (LawAt D)) (fix : Γ.toMeasure = (Update D) fallback Γ) :
    ∃ r : Al D → Al D, (∀ a, (r a).val.1 = a.val.1) ∧ (∀ a b, a.val.1 = b.val.1 → r a = r b) ∧
      avg (LawAt D) (fun a => variation Γ (LawAt D) a (r a)) ≤
        896 * ((k:ℝ)+1)^2 * (1/2:ℝ)^D := by
  have ex := tree_exact hk hd fixed D
  obtain ⟨z,hz⟩ := common_reverse hd hk _ ex win small
  refine ⟨representative hd hk _ ex.2 z hz,fun _ => rfl,?_,?_⟩
  · intro a b eq
    exact Subtype.ext (Prod.ext eq rfl)
  refine (representative_avg hd hk _ Γ ex.2 z hz).trans ?_
  have one := past_bound hd hk fixed win small cut D Γ fallback cal fix
  have two := colour_bound hd hk _ Γ ex.1 win small cut fallback ex.2 cal fix
  have close := spread_tree hd hk fixed win small cut D
  have nn := (spread_range (Hist D)).1
  linarith only [one,two,mul_le_mul_of_nonneg_left close (sq_nonneg ((k:ℝ)+1)),
    mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) nn]

include fixed win small cut in
theorem reverse_limit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D in atTop, ∀ (Γ : Channel (Al D)) (fallback : Posterior (Al D)),
      Calibrated Γ (LawAt D) → Γ.toMeasure = (Update D) fallback Γ →
      ∃ r : Al D → Al D, (∀ a, (r a).val.1 = a.val.1) ∧ (∀ a b, a.val.1 = b.val.1 → r a = r b) ∧
        avg (LawAt D) (fun a => variation Γ (LawAt D) a (r a)) ≤ ε := by
  have tend : Tendsto (fun D : ℕ => 896 * ((k:ℝ)+1)^2 * (1/2:ℝ)^D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (896 * ((k:ℝ)+1)^2)
  filter_upwards [tend.eventually (gt_mem_nhds he)] with D h Γ fallback cal fix
  obtain ⟨r,hr,eq,bd⟩ := reverse_bound hd hk fixed win small cut D Γ fallback cal fix
  exact ⟨r,hr,eq,bd.trans h.le⟩

include fixed win small cut in
theorem reverse_factor (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D in atTop, ∀ (Γ : Channel (Al D)) (fallback : Posterior (Al D)),
      Calibrated Γ (LawAt D) → Γ.toMeasure = (Update D) fallback Γ →
      ∃ t : Half (Hist D).J k → Al D, (∀ a : Al D, (t a.val.1).val.1 = a.val.1) ∧
        avg (LawAt D) (fun a => variation Γ (LawAt D) a (t a.val.1)) ≤ ε := by
  filter_upwards [reverse_limit hd hk fixed win small cut ε he] with D h Γ fallback cal fix
  obtain ⟨r,hr,eq,bd⟩ := h Γ fallback cal fix
  have exists_a : Nonempty (Al D) := by
    by_contra! h
    have e := (LawAt D).total
    simp at e
  let t (x : Half (Hist D).J k) := if h : ∃ a : Al D, a.val.1 = x then r h.choose
    else Classical.choice exists_a
  have te (a : Al D) : t a.val.1 = r a := by
    have h : ∃ b : Al D, b.val.1 = a.val.1 := ⟨a,rfl⟩
    unfold t
    rw [dite_eq_left h]
    exact eq _ _ h.choose_spec
  refine ⟨t,fun a => by rw [te,hr],?_⟩
  simp only [te]
  exact bd

#print axioms reverse_bound
#print axioms reverse_factor
end Response.ERLower.WordKernel
