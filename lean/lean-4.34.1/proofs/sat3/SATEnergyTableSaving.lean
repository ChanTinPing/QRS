module

public import SATEnergyPriceColumnsBary
public import SATEnergyCostHead
@[expose] public section
noncomputable section
open scoped Classical Topology
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {X A K J W Y : Type} [Fintype X] [Nonempty X] [Fintype A] [Fintype K] [Fintype W]
    [Countable J] (p : Probe.Law A) (w : K → X → A)
    (v : ReportLaw A) (c : K → Bool)

def rowGain := (∑ i, (Probe.uniform X).w i * wordTax p w i) -
  fullPrice p (Probe.uniform X) w v c

theorem gain_nonneg (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i) :
    0 ≤ rowGain p w v c := by
  have h₀ := cut_saving p (Probe.uniform X) w v c h hp ∅
  simpa only [headPrice,headZ,sum_empty,cash,zero_mul,integral_zero,sub_zero,
    add_zero,rowGain] using h₀

variable (f : A → Option J) (tags : W → K → J) (a : W → ℝ) (π : J → ℝ)
    (N : ℕ) (g : A → Y) (r : J → Y)

theorem table_save (h : ReportLaw.Bary p v) (hp : ∀ i, 0 < p.w i)
    (hg : Function.Injective g) (ht : Function.Injective tags)
    (hd : ∀ t k b, f b = some (tags t k) ↔ g b = r (tags t k))
    (hc : ∀ t k, fibreWeight f p.w (some (tags t k)) = π (tags t k))
    (ha : ∀ t, a t = (Nat.card {i // ∀ k,g (w k i) = r (tags t k)} : ℝ)/N) :
    finiteSaving tags a π (fun k => cutLaw f (v (c k))) ≤
      (Nat.card X : ℝ) / N * rowGain p w v c := by
  let P (x : X) (t : W) := ∀ k,f (w k x)=some (tags t k)
  let mark (x : X) := if d : ∃ t,P x t then some d.choose else none
  have he (x t) : mark x = some t ↔ P x t := by
    unfold mark
    split
    next h =>
      rw [Option.some.injEq]
      exact ⟨fun d => d ▸ h.choose_spec,fun h' => ht (funext fun k =>
        Option.some.inj ((h.choose_spec k).symm.trans (h' k)))⟩
    next h => simp [not_exists.mp h t]
  have hs (x t) (hxt : mark x=some t) (k) (b) : f b = some (tags t k) ↔ b = w k x := by
    rw [hd,← (hd t k (w k x)).mp ((he x t).mp hxt k),hg.eq_iff]
  refine save_any_head p (Probe.uniform X) w v c f tags mark _ a π hs ?_ ?_ h hp
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro x t hx k
    rw [←hc,fibreWeight,sum_filter]
    simp only [hs x t hx k,sum_ite_eq',mem_univ,ite_true]
  · intro t
    have eq : Nat.card {i // ∀ k,g (w k i) = r (tags t k)} =
        Nat.card {i // mark i = some t} :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl X) (fun i => by
        simp only [Equiv.refl_apply,he,P,hd]))
    rw [ha,eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
    have h₁ := EnergyBridge.uniform_indicator_mass (fun x => mark x = some t)
    simp only [avg,mul_ite,mul_one,mul_zero,← sum_filter] at h₁
    rw [h₁]
    have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [div_mul_div_comm,mul_comm (Fintype.card X:ℝ),mul_div_mul_right _ _ hX]

#print axioms table_save
end Response.SATModel.ReverseReport
