module

public import RegularPlantedMass
public import RegularPlantedCentral
public import RegularDensityLaw
public import Response.Regular.ChannelSharp
@[expose] public section

/-! The two normalized central-window laws for every fixed-point-free
involution on the sockets. No convergence of any tilted count is assumed. -/
open Finset Filter Real Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked

def bandwidth (N : ℕ) := (√(√(N:ℝ)))⁻¹

private theorem root_top (d : ℕ) : Tendsto (fun n : ℕ => √(√(n:ℝ))) (admissible d) atTop :=
  (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mono_left inf_le_left

theorem bandwidth_small (d : ℕ) : Tendsto bandwidth (admissible d) (𝓝 0) :=
  (root_top d).inv_tendsto_atTop

theorem bandwidth_large (d : ℕ) :
    Tendsto (fun n : ℕ => √(n:ℝ)*bandwidth n) (admissible d) atTop := by
  refine (root_top d).congr fun n => ?_
  unfold bandwidth
  generalize h : √(n:ℝ) = y
  have hn : 0 ≤ y := h ▸ Real.sqrt_nonneg _
  rcases hn.eq_or_lt with rfl|hy
  · simp
  rw [← div_eq_mul_inv,eq_div_iff (Real.sqrt_pos.mpr hy).ne',Real.mul_self_sqrt hn]

private def edges (d n : ℕ) : ℕ := n * (d+1) / 2

private theorem sizes (d : ℕ) :
    Tendsto (fun n : ℕ => n) (admissible (d+1)) atTop ∧
    Tendsto (edges d) (admissible (d+1)) atTop ∧
    ∀ᶠ n in admissible (d+1), n*(d+1) = edges d n * 2 := by
  have top : Tendsto (fun n : ℕ => n) (admissible (d+1)) atTop :=
    tendsto_id.mono_left inf_le_left
  refine ⟨top,tendsto_atTop.2 (fun m => ?_),?_⟩
  · filter_upwards [top.eventually (eventually_ge_atTop (m*2))] with n hn
    have : n ≤ n * (d+1) := Nat.le_mul_of_pos_right n (Nat.succ_pos d)
    unfold edges
    omega
  · refine eventually_inf_principal.mpr (Eventually.of_forall fun n he => ?_)
    obtain ⟨m,hm⟩ := (show Even ((d+1)*n) from he)
    unfold edges
    rw [mul_comm n,hm]
    omega

private theorem edge_card {d n : ℕ} {E : Type} [Fintype E]
    (φ : E × Bool ≃ socket n (d+1)) : Fintype.card E = edges d n := by
  have h := Fintype.card_congr φ
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  unfold edges
  omega

variable {k d : ℕ} {p : ℝ} (g : FixedInput (Fin k) d p) (h : 20 ≤ k)
    (room : 2*k ≤ d) (s : 20*d < k^2) (a : endpoint k (3/5) ≤ p)
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (pairs : ∀ᶠ n in admissible (d+1), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (η : ℕ → ℝ) (small : Tendsto η (admissible (d+1)) (𝓝 0))
    (large : Tendsto (fun n : ℕ => √(n:ℝ) * η n) (admissible (d+1)) atTop)

include large in
private theorem eventual_nonneg : ∀ᶠ n in admissible (d+1), 0 ≤ η n := by
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with n hn
  exact le_of_not_gt fun e => hn.not_ge (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) e.le)

local instance (d : ℕ) : (admissible d).IsCountablyGenerated := by
  unfold admissible
  infer_instance

include g h room s a pairs small large

theorem single_total (hc : 0 < singleConstant k d p) :
    Tendsto (fun n => ∑ ω, density (τ n) Prod.swap portPair (singleTilt k d p η n) ω)
      (admissible (d+1)) (𝓝 1) := by
  obtain ⟨hn,hm,slots⟩ := sizes d
  have u := Channel.first_limit g h room s a hn hm slots small large
  have v := u.div_const (singleConstant k d p)
  rw [show Slot.constant _ _ _ = singleConstant k d p from rfl,div_self hc.ne'] at v
  refine v.congr' ?_
  filter_upwards [pairs] with n hp
  obtain ⟨E,φ,hφ⟩ := exists_pair_coordinates (τ n) hp.1 hp.2
  let : Fintype E := Fintype.ofInjective (fun a => φ (a,false))
    (fun _ _ h => congrArg Prod.fst (φ.injective h))
  rw [single_mass φ (τ n) hφ k p η,edge_card φ,div_div]

theorem pair_total (hc : 0 < pairConstant k d p) :
    Tendsto (fun n => ∑ ω, density (τ n) replicaRev replicaPort (pairTilt k d p η n) ω)
      (admissible (d+1)) (𝓝 1) := by
  obtain ⟨hn,hm,slots⟩ := sizes d
  have model := Mesh.double g (by rw [Fintype.card_fin]; omega) (by simpa)
  rw [Fintype.card_fin] at model
  have inv := Slot.admissible g (by omega) (Channel.admissibility g h room s a)
  have u := Slot.local_limit model (by omega) inv hn hm slots small large
  have v := u.div_const (pairConstant k d p)
  rw [show Slot.constant _ _ _ = pairConstant k d p from rfl,div_self hc.ne'] at v
  refine v.congr' ?_
  filter_upwards [pairs] with n hp
  obtain ⟨E,φ,hφ⟩ := exists_pair_coordinates (τ n) hp.1 hp.2
  let : Fintype E := Fintype.ofInjective (fun a => φ (a,false))
    (fun _ _ h => congrArg Prod.fst (φ.injective h))
  rw [pair_mass φ (τ n) hφ k p η,edge_card φ,div_div]
  rfl

theorem single_normalized (hc : 0 < singleConstant k d p) :
    Normalized τ Prod.swap portPair (singleTilt k d p η) (starLaw p) :=
  ⟨fun _ _ => windowTilt_nonneg _ _ (mul_pos (exp_pos _) hc).le _,
    Eventually.of_forall fun _ _ ht => single_zero g ht,
    single_central k d p η (eventual_nonneg η large) small,
    single_total g h room s a τ pairs η small large hc⟩

theorem pair_normalized (hc : 0 < pairConstant k d p) :
    Normalized τ replicaRev replicaPort (pairTilt k d p η) (replica (starLaw p)) :=
  ⟨fun _ _ => windowTilt_nonneg _ _ (mul_pos (exp_pos _) hc).le _,
    Eventually.of_forall fun _ _ ht => pair_zero g ht,
    pair_central k d p η (eventual_nonneg η large) small,
    pair_total g h room s a τ pairs η small large hc⟩

#print axioms single_normalized
#print axioms pair_normalized
end Response.Regular.PairingLimit.Planted
