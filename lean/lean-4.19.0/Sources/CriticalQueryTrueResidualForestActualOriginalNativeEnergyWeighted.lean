module

public import CriticalQueryTrueResidualForestActualOriginalNativeHostCaps
public import CriticalQueryTrueResidualForestActualOriginalDensitySmall
public import CriticalQueryTrueResidualForestActualOriginalStoppedEnergy
public import CriticalQueryTrueResidualForestActualOriginalWeightedTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 4500000 in
theorem native_actual_original_weighted_density_energy_at_late_stop
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let p := FixedRawHostWindow.mean G/(n:ℝ)
    nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false →
    nativeActualTerminalEnergy n z≤R^(301/100:ℝ) →
    ∀ (r K₀ N K : ℕ) (hr : r<(univ : Finset (Fin n)).card), (r:ℝ)≤2*R →
    N≤r → 1≤K → (K:ℝ)≤R^(21/50:ℝ) →
    ∃ Δ B : ℕ, ∃ E β : ℝ, 0≤E ∧ E≤R ∧ 0≤β ∧ R*β≤ε ∧ (Δ:ℝ)≤2*R ∧
      (B:ℝ)≤R^(1/200:ℝ) ∧ (∀ x,(neighbors G x).card≤Δ) ∧
      (∀ x y,x≠y → (univ.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B) ∧
      sliceMean univ r (fun S=>if forestHoleRowsBad G univ S K p E then (1:ℝ) else 0)≤β ∧
      ∀ (guard : (j : ℕ)→Path (IntegerAction n×OrderedArrival n (Fin n)) j→Prop),
      let T := initCanonical univ r hr.le
      let Q := fun S=>forestOriginalSliceDensityError G univ S Δ K p E ((n:ℝ)/8)
      (∑ j∈range (N+1),pathMean (orderedTrueTape G n j T)
        (fun w=>if firstLateEmpty K₀ j (mapPath Prod.fst j w)=some j ∧ guard j w then
          let F := orderedForwardCursor G n j T w
          pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
            (fun S=>R*(Q (F.state.processed∪S))^2) else 0))≤ε := by
  obtain ⟨a,ha,ha1,hSc⟩ := native_original_source_energy_small ε hε
  have hTail := (native_original_row_tail_weighted a ha 1).eventually
    (eventually_le_nhds hε)
  filter_upwards [hSc,native_original_forest_host_caps a ha,hTail,eventually_ge_atTop (256:ℕ)] with n hSc hCaps hTail hn
  intro z
  dsimp only
  intro hG hEU r K₀ N K hr hrU hN₀ hK hKU
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let p := D/(n:ℝ)
  let U := nativeActualTerminalEnergy n z
  have hn0 : 0<n := by omega
  have hnP : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
  have hR0 : 0<R := Real.sqrt_pos.mpr hnP
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hnP.le
  have hR16 : 16≤R := by
    have h := Real.sqrt_le_sqrt (show (256:ℝ)≤n by exact_mod_cast hn)
    simpa only [R,show √(256:ℝ)=16 from by
      rw [show (256:ℝ)=16^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤16)]] using h
  obtain ⟨hDL,hDU,Δ,B,hΔ',hB',hΔ,hB,hCorr⟩ := hCaps z hG
  let E := 16*a*R+1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1))
  let β := nativeOriginalRowTail a n
  have hβ : 0≤β := by unfold β nativeOriginalRowTail; positivity
  have hU0 : 0≤U := by unfold U nativeActualTerminalEnergy; positivity
  have hE := hSc (B:ℝ) (K:ℝ) U (Nat.cast_nonneg _) hB' (Nat.cast_nonneg _) hKU hU0 hEU
  have hMean : ∑ x : Fin n,∑ y : Fin n,forestAdjMatrix G x y=(n:ℝ)*D := by
    have hm := forest_actual_mean_degree_eq (univ : Finset (Fin n)) G (by simp; exact hn0)
    simpa only [forestHostDegree,card_univ,Fintype.card_fin] using! hm
  have hUV : ∑ x : Fin n,((∑ y : Fin n,forestAdjMatrix G x y)-D)^2≤U := by
    simp_rw [forest_adj_degree_card]
    change (∑ x : Fin n,(degreeReal G x-D)^2)≤(euclid (fun x=>degreeReal G x-D))^2
    unfold euclid
    rw [Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)]
  have hP0 : 0≤p := by
    unfold p
    exact div_nonneg (by linarith only [hDL,hR0]) hnP.le
  have hpL : 1/(2*R)≤p := by
    unfold p
    rw [←hR2]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hDL (show 0≤2*R by positivity)]
  have hpU : p≤2/R := by
    unfold p
    rw [←hR2]
    apply (div_le_div_iff₀ (by positivity) hR0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hDU hR0.le,sq_nonneg R]
  have hd : D=p*(n:ℝ) := by unfold p; field_simp
  have hBN : ((B:ℝ)+1)^2≤4*R^(1/100:ℝ) := by
    have hR1 : 1≤R := by linarith only [hR16]
    have h1 : 1≤R^(1/200:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    have hb : (B:ℝ)+1≤2*R^(1/200:ℝ) := by linarith only [hB',h1]
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast hR0.le]
    norm_num
  have hCg (x y : Fin n) (hxy : x≠y) : (univ.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B := by
    have he : univ.filter (fun v=>G.Adj x v∧G.Adj y v)=hostHits G x (neighbors G y) := by
      ext v; simp [neighbors,hostHits,and_comm]
    rw [he]; exact hB x y hxy
  have hRows := forest_original_row_physical_omission_gate G univ r Δ B K R p D (a*R) a hR16
    (by simp [hR2]) hrU hΔ' hBN (fun x _ y _ hyx=>hCg x y hyx.symm) (fun x _=>hΔ x)
    hP0 hpU (by simpa only [card_univ,Fintype.card_fin] using hd) (by linarith only [hDU,hR0])
    (by positivity) le_rfl (fun x _=>hCorr x) ha ha1
  dsimp only at hRows
  have hRows' : sliceMean univ r (fun S=>if forestHoleRowsBad G univ S K p E then (1:ℝ) else 0)≤β := by
    refine (sliceMean_mono _ _ _ _ ?_).trans hRows
    intro S
    by_cases hG : forestHoleRowsBad G univ S K p E
    · rw [ite_eq_left hG,ite_eq_left (show ∃ J⊆S,J.card≤K ∧ ∃ v∈residualClosedHole G univ (S\J),
        E≤|(∑ y∈residualClosedHole G univ (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G univ (S\J)).card:ℝ)| from hG)]
    · rw [ite_eq_right hG]
      split <;> norm_num
  have hRows1 : sliceMean univ r (fun S=>if ForestGoodHoleRows G univ S p E then (0:ℝ) else 1)≤β := by
    apply forest_actual_single_omission_bad_mass G univ r p E β
    refine (sliceMean_mono _ _ _ _ ?_).trans hRows'
    intro S
    split
    · rename_i hx
      obtain ⟨J,hJ,hJk,x,hx,he⟩ := hx
      have hh : forestHoleRowsBad G univ S K p E := ⟨J,hJ,hJk.trans hK,x,hx,he⟩
      rw [ite_eq_left hh]
    · split <;> norm_num
  have hTailR : R*β≤ε := by simpa only [R,β,Real.rpow_one] using hTail
  refine ⟨Δ,B,E,β,hE.1,hE.2.1,hβ,hTailR,hΔ',hB',hΔ,hCg,hRows',?_⟩
  intro guard
  have hRoom : 2*(2*Δ+2)≤(univ : Finset (Fin n)).card-r := by
    have hRN : (r:ℝ)+2*(2*(Δ:ℝ)+2)≤(n:ℝ) := by
      rw [←hR2]
      nlinarith only [hrU,hΔ',mul_le_mul_of_nonneg_right hR16 hR0.le,hR16]
    have hRN' : r+2*(2*Δ+2)≤n := by exact_mod_cast hRN
    rw [card_univ,Fintype.card_fin]
    omega
  let x₀ : Fin n := ⟨0,hn0⟩
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have hh := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at hh
    omega
  have hStar : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z :=
    physical_terminal_sampleHost_isTriangleFree n z
  have hT := forest_original_density_energy_once_at_native_stop G r n K₀ N Δ B K hr hN₀ x₀
    hCap hΔ hCg hRoom hStar R p D E β ((n:ℝ)/8) U (by linarith only [hR16])
    (by simp [hR2]) hrU hΔ' hpL hpU (by simpa only [Fintype.card_fin] using hd)
    (by linarith only [hDU,hR0]) hE.1 hE.2.1 hβ (by rw [hR2])
    (by simpa only [Fintype.card_fin] using hMean) hUV hRows1 guard
  exact hT.trans hE.2.2

#print axioms native_actual_original_weighted_density_energy_at_late_stop
end
end JSP960.CriticalQuery.FixedSample

