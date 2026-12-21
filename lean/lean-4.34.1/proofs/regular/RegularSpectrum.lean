module

public import RegularWindow
public import Response.Regular.ChannelSpectrum
@[expose] public section

/-! The two normalizing constants and the spectral hypotheses in the
window criterion are forced by the planted channel. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Slot Pivot Response.ER.Profile
variable {k u : ℕ} {p : ℝ}

def singleConstant (k n : ℕ) (p : ℝ) :=
  Slot.constant (singlePort (n:=n) (C:=Fin k)) (fun y => starLaw p y.val) (headTable p n)

def pairConstant (k n : ℕ) (p : ℝ) :=
  Slot.constant (wordPorts (d:=n) (C:=Fin k)) (pairedLaw p) (Low.reference p)

theorem planted_constants (o : Fin k) (g : FixedInput (Fin k) (u+1) p)
    (size : 20 ≤ k) (s : 20*(u+1) < k^2)
    (win : Twin.RateWindow k (u+2) p) :
    let x := Channel.spectrum o p u
    let D := ((u+2:ℕ):ℝ)-1
    0 < singleConstant k (u+1) p ∧ (∀ i j, |D*x i*x j| < 1) ∧
    pairConstant k (u+1) p / (singleConstant k (u+1) p)^2 =
      exp (-log (pairDet D x)/2) := by
  intro x D
  have eq : D = ((u+1:ℕ):ℝ) := by unfold D; push_cast; ring
  rw [eq]
  have hk : 20 ≤ Fintype.card (Fin k) := by simpa
  have hs : 20*(u+1) < (Fintype.card (Fin k))^2 := by simpa
  have a : (Fintype.card (Fin k):ℝ)*(1-(Fintype.card (Fin k):ℝ)*p) ≤ 1 := by
    rw [Fintype.card_fin]
    have z : 20 ≤ (k:ℝ) := by exact_mod_cast size
    have pos : 0 < (k:ℝ) := by linarith
    have h := win.1.1
    rw [endpoint,div_le_iff₀ pos] at h
    calc (k:ℝ)*(1-k*p) ≤ k*((3/5)/(k-1:ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) pos.le
         _ ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ (by linarith)]; linarith
  obtain ⟨lin,sq⟩ := Read.conditions o (Channel.bounds g hk hs a)
  refine ⟨?_,sq,Channel.ratio o g hk hs a⟩
  have det := (flag_positive (Read.flag o (Channel.laws g)) lin sq
    (s:=((u+1:ℕ):ℝ)) ⟨Nat.cast_nonneg _,le_rfl⟩).1
  exact inv_pos.mpr (Real.sqrt_pos.mpr det)


theorem window_sizes :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p →
      20 ≤ k ∧ 3 ≤ u+2 ∧ 20*(u+1) < k^2 := by
  have top : Tendsto (fun i : ℕ => i) atTop atTop := tendsto_id
  filter_upwards [eventually_ge_atTop (20:ℕ),
    (log_grows top).eventually (eventually_ge_atTop 10),
    (log_ratio top).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1700))] with k hk l q
  intro u p win
  have a : 0 ≤ deficit k (u+2) := by linarith only [q,win.2.2.1]
  have b := win.2.2.2
  have z : 20 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  have r : log k < (1/1700) * (k:ℝ) := (div_lt_iff₀ pos).mp q
  unfold deficit at a b
  push_cast at a b
  refine ⟨hk,?_,?_⟩
  · have hh : (3:ℝ) ≤ (u:ℝ)+2 := by
      nlinarith only [b,z,l,mul_le_mul_of_nonneg_left l pos.le]
    exact_mod_cast hh
  · have hh : 20*((u:ℝ)+1) < (k:ℝ)^2 := by
      nlinarith only [a,l,mul_lt_mul_of_pos_left r pos, sq_nonneg (k:ℝ)]
    exact_mod_cast hh

/-- Inputs still required from the marked-star enumeration. In particular
there are no free eigenvalues or fitted normalizing constants. -/
structure PlantedData {k : ℕ} (o : Fin k) (u : ℕ) (p : ℝ) (j : ℕ) (δ ρ : ℝ) where
  E : Ensemble
  project : (N : ℕ) → E.Sample N → Config (u+2) N
  τ : (N : ℕ) → socket N (u+2) → socket N (u+2)
  pairs : ∀ᶠ N in admissible (u+2), Function.Involutive (τ N) ∧ ∀ i, τ N i ≠ i
  valid : ∀ᶠ N in admissible (u+2), ∀ ω, E.keep N ω →
    ∃ G, realizes G (mate (τ N) (project N ω)) ∧ G.Colorable k
  b : ℕ → ℝ
  part : ∀ i, 0 ≤ b i ∧ b i ≤ Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+1))
  cycle : ∀ i, b (i+2) < Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+2+1))
  single : E.Joint project (tours τ)
    (fun i => cycleRate ((u+1:ℕ):ℝ) (i+2) * allowed (Channel.spectrum o p u) b (i+2))
    (firstBan ((u+1:ℕ):ℝ) (Channel.spectrum o p u) b) (admissible (u+2))
  length : E.LengthBound (admissible (u+2))
  F : Ensemble
  both : F.Moments (bothBan ((u+1:ℕ):ℝ) (Channel.spectrum o p u) b) (admissible (u+2))
  err : ℕ → ℝ
  vanish : Tendsto err (admissible (u+2)) (𝓝 0)
  low : LowBound (k := k) p j δ ρ E project F
    (singleConstant k (u+1) p) (pairConstant k (u+1) p) err

theorem planted_window {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p → FixedInput (Fin k) (u+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ o : Fin k, PlantedData o u p j δ ρ → Tendsto (cdf (u+2) k) (admissible (u+2)) (𝓝 1) := by
  filter_upwards [colourable_window hd hu ht,window_sizes] with k h hs
  intro u p win g
  obtain ⟨size,hn,room⟩ := hs u p win
  obtain ⟨j,ρ,pos,hj⟩ := h (u+1) p hn win
  refine ⟨j,ρ,pos,fun o D => ?_⟩
  obtain ⟨hp,spec,ratio⟩ := planted_constants o g size room win
  have eq : ((u+1+1:ℕ):ℝ)-1 = ((u+1:ℕ):ℝ) := by push_cast; ring
  refine hj (I := _) ⟨D.E,D.project,D.τ,D.pairs,D.valid,Channel.spectrum o p u,D.b,spec,?_,?_,
    singleConstant k (u+1) p,pairConstant k (u+1) p,hp,ratio,?_,D.length,D.F,?_,
    D.err,D.vanish,D.low⟩
  · intro i
    rw [← Channel.traces o g i]
    exact D.part i
  · intro i
    rw [allowed,← Channel.traces o g (i+2)]
    exact sub_pos.mpr (D.cycle i)
  · rw [eq]
    exact D.single
  · rw [eq]
    exact D.both

#print axioms planted_window
#print axioms planted_constants
end Response.Regular.PairingLimit
