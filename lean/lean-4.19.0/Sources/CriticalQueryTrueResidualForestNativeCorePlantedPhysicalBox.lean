module

public import CriticalQueryTrueResidualForestNativeCorePlantedQuota
public import CriticalQueryTrueResidualForestNativeCorePlantedPoissonReference
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_planted_physical_count_box (G : SimpleGraph V) [DecidableRel G.Adj]
    (K S : Finset V) (hKS : K⊆S) {F : LiveState V} {ys : List (Observation V)}
    (hr : TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F)
    (hn : ∀ x,.restart x∉ys) (x : V) (hx : x∉F.processed)
    (L T D₀ D B nMin qMin : ℝ)
    (hLen : (ys.length:ℝ)≤T) (hReach : ((forestPlantedReachSet G S K).card:ℝ)≤L)
    (hD : ∀ y,degreeReal G y≤D) (hD₀ : D₀≤degreeReal G x)
    (hB : ∀ y,codegreeOff G y x≤B) :
    let U₀ := (univ : Finset V)\K
    let N₀ := (U₀.card:ℝ)
    let k₀ := ((S∩U₀).card:ℝ)
    let N := (F.unseen.card:ℝ)
    let k := ((S∩F.unseen).card:ℝ)
    let q₀ := k₀/N₀
    let m := ((hostHits G x F.unseen).card:ℝ)
    let C := (K.card:ℝ)+T*B
    0<nMin → nMin+D+T*D≤N₀ → 0<qMin → qMin*N₀≤k₀-L →
    D₀≥C →
    0<k ∧ N-m≥nMin ∧ m≤degreeReal G x ∧ degreeReal G x-m≤C ∧
      |k/N-q₀|≤(L+q₀*T*D)/nMin ∧
      qMin≤k/N ∧ (D₀-C)*qMin≤m*(k/N) := by
  dsimp only
  let U₀ := (univ : Finset V)\K
  let N₀ := (U₀.card:ℝ)
  let k₀ := ((S∩U₀).card:ℝ)
  let N := (F.unseen.card:ℝ)
  let k := ((S∩F.unseen).card:ℝ)
  let q₀ := k₀/N₀
  let m := ((hostHits G x F.unseen).card:ℝ)
  let C := (K.card:ℝ)+T*B
  intro hnM hN₀ hqMin hqK hC
  change nMin+D+T*D≤N₀ at hN₀
  change qMin*N₀≤k₀-L at hqK
  change C≤D₀ at hC
  obtain ⟨hU,hNU,hm₀,hm1⟩ := forest_planted_physical_row_depletion G K S hr hn x hx D B hD hB
  obtain ⟨hku,hkl⟩ := forest_planted_physical_quota_depletion G K S hKS (nodup_toList K) hr hn
  have hDNon : 0≤degreeReal G x := by unfold degreeReal; positivity
  have hDpos : 0≤D := hDNon.trans (hD x)
  have hB0 : 0≤B := by simpa [codegreeOff] using hB x
  have hNdiff : N₀-N≤T*D := hNU.trans (mul_le_mul_of_nonneg_right hLen hDpos)
  have hNle : N≤N₀ := by
    change (F.unseen.card:ℝ)≤(U₀.card:ℝ)
    exact_mod_cast card_le_card hU
  have hkU : k≤k₀ := by
    change ((S∩F.unseen).card:ℝ)≤((S∩U₀).card:ℝ)
    exact_mod_cast hku
  have hkL : k₀-k≤L := by
    have hh : k₀≤k+((forestPlantedReachSet G S K).card:ℝ) := by
      change ((S∩U₀).card:ℝ)≤((S∩F.unseen).card:ℝ)+_
      exact_mod_cast hkl
    linarith only [hh,hReach]
  have hmD : m≤D := (sub_nonneg.mp hm₀).trans (hD x)
  have hNN : nMin≤N-m := by linarith only [hNdiff,hN₀,hmD]
  have hm : 0≤m := by unfold m; positivity
  have hN : 0<N := by linarith only [hnM,hm,hNN]
  have hN0 : 0<N₀ := hN.trans_le hNle
  have hK : 0<k := by linarith only [mul_pos hqMin hN0,hkL,hqK]
  have hL : degreeReal G x-m≤C := hm1.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hLen hB0) _)
  have hlo : qMin≤k/N := by
    apply (le_div_iff₀ hN).mpr
    have hh := mul_le_mul_of_nonneg_left hNle hqMin.le
    linarith only [hh,hqK,hkL]
  have hh := forest_planted_rate_fraction_motion (k/N) q₀ N N₀ k k₀ L (T*D) hN hN0
    (Nat.cast_nonneg _) rfl rfl (sub_nonneg.mpr hkU) hkL (sub_nonneg.mpr hNle) hNdiff
  have hM : 0≤L+q₀*T*D := by
    have hhL : 0≤L := (sub_nonneg.mpr hkU).trans hkL
    have hhT : 0≤T := (Nat.cast_nonneg _).trans hLen
    have hhq : 0≤q₀ := by unfold q₀ k₀ N₀; positivity
    positivity
  refine ⟨hK,hNN,sub_nonneg.mp hm₀,hL,?_,hlo,?_⟩
  · change |k/N-q₀|≤(L+q₀*T*D)/nMin
    rw [mul_assoc q₀ T D]
    exact hh.trans (div_le_div_of_nonneg_left (by rw [←mul_assoc]; exact hM) hnM (by linarith only [hNN,hm]))
  · have hmL : D₀-C≤m := by linarith only [hD₀,hL]
    exact mul_le_mul hmL hlo hqMin.le hm

#print axioms forest_planted_physical_count_box
end
end JSP960.CriticalQuery.FixedSample
