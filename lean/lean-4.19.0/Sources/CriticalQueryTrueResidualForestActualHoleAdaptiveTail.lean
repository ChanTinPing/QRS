module

public import CriticalQueryTrueResidualForestActualHoleDensityEvent
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestHoleRowsTolerance (N N₀ : ℝ) (k D B K : ℕ) (p d σ ts tr : ℝ) : ℝ :=
  tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestHoleRowCenterBudget N N₀ k D B K d σ+σ+
    p*(ts+(K:ℝ)*((D:ℝ)+1)+N*forestHoleSizeCenterBudget N k D σ)

def forestHoleAzumaBill (k D : ℕ) (θ t : ℝ) : ℝ :=
  2*Real.exp ((k:ℝ)*(θ*((D:ℝ)+1))^2-θ*t)

omit [DecidableEq V] in
theorem forest_slice_union3 (R : Finset V) (k : ℕ) (A B C D : Finset V→Prop)
    (h : ∀ S ∈ R.powersetCard k,A S → B S∨C S∨D S) :
    sliceMean R k (fun S=>if A S then 1 else 0)≤
      sliceMean R k (fun S=>if B S then 1 else 0)+
      sliceMean R k (fun S=>if C S then 1 else 0)+
      sliceMean R k (fun S=>if D S then 1 else 0) := by
  classical
  unfold sliceMean
  rw [←add_div,←add_div,←sum_add_distrib,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S hS
  by_cases ha : A S
  · rw [ite_eq_left ha]
    rcases h S hS ha with hb|hc|hd
    · rw [ite_eq_left hb]
      split <;> split <;> norm_num
    · rw [ite_eq_left hc]
      split <;> split <;> norm_num
    · rw [ite_eq_left hd]
      split <;> split <;> norm_num
  · rw [ite_eq_right ha]
    split <;> split <;> split <;> norm_num

omit [DecidableEq V] in
theorem forest_slice_indicator_congr (R : Finset V) (k : ℕ) (A B : Finset V→Prop)
    [DecidablePred A] [DecidablePred B] (h : ∀ S,A S ↔ B S) :
    sliceMean R k (fun S=>if A S then 1 else 0)=sliceMean R k (fun S=>if B S then 1 else 0) := by
  unfold sliceMean
  congr 1
  apply sum_congr rfl
  intro S _
  dsimp only
  by_cases ha : A S
  · rw [ite_eq_left ha,ite_eq_left ((h S).mp ha)]
  · rw [ite_eq_right ha,ite_eq_right (fun hb=>ha ((h S).mpr hb))]

set_option maxHeartbeats 1600000 in
theorem forest_actual_hole_density_adaptive_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (k D B K : ℕ)
    (hK : 1≤K)
    (hRoom : k<R.card-(D+1))
    (hSmall : 2*(2*D+2)≤R.card-k)
    (hSmallRow : 2*D≤R.card-(D+1)-k)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,x≠y → (R.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (p d σ : ℝ) (hp : 0≤p) (hd : d=p*(R.card:ℝ))
    (hδ : ∀ y∈R,|((R.filter (G.Adj y)).card:ℝ)-d|≤σ)
    (hMass : ∑ x∈R,∑ y∈R,forestAdjMatrix G x y=(R.card:ℝ)*d)
    (θs θr ts tr h t : ℝ) (hθs : 0≤θs) (hθr : 0≤θr) (hh : 0<h) (ht : 0<t)
    (hθD : θs*((D:ℝ)+1)≤1) (hθB : θr*((B:ℝ)+1)≤1) :
    let N := (R.card:ℝ)
    let N₀ := ((R.card-(D+1):ℕ):ℝ)
    let E := forestHoleRowsTolerance N N₀ k D B K p d σ ts tr
    let α := forestHoleAzumaBill k D θs ts
    let β := α+N*forestHoleAzumaBill k B θr tr
    (0≤E) →
    (h+ts+N*forestHoleSizeCenterBudget N k D σ≤N*Real.exp (-((k:ℝ)/N)*d)) →
    sliceMean R k (fun S=>if ∃ J⊆S,J.card≤K ∧
       (t+(K:ℝ)*forestPhysicalSwapBudget D p E)/h^2 <
       |forestHoleDensity G (residualClosedHole G R (S\J))-p| then 1 else 0)≤
      β + α + (forestPhysicalVarianceBudget R.card k D p E β+
        (forestPhysicalMeanBudget G R k D B p d)^2)/t^2 := by
  classical
  dsimp only
  intro hE hsize
  let N := (R.card:ℝ)
  let N₀ := ((R.card-(D+1):ℕ):ℝ)
  let E := forestHoleRowsTolerance N N₀ k D B K p d σ ts tr
  let α := forestHoleAzumaBill k D θs ts
  let β := α+N*forestHoleAzumaBill k B θr tr
  let μ := sliceMean R k (fun S=>((residualClosedHole G R S).card:ℝ))
  let A := fun S=>∃ J⊆S,J.card≤K ∧ (t+(K:ℝ)*forestPhysicalSwapBudget D p E)/h^2 <
    |forestHoleDensity G (residualClosedHole G R (S\J))-p|
  let BR := fun S=>forestHoleRowsBad G R S K p E
  let BS := fun S=>ts ≤ |((residualClosedHole G R S).card:ℝ)-μ|
  let BF := fun S=>t≤|forestPhysicalDensityDrop G R S p|
  have hk : k<R.card := hRoom.trans_le (Nat.sub_le _ _)
  have hs : 2*(D+1)≤R.card-k := by omega
  have hdn : 0≤d := hd.symm ▸ mul_nonneg hp (Nat.cast_nonneg _)
  have hR : sliceMean R k (fun S=>if BR S then 1 else 0)≤β := by
    rw [forest_slice_indicator_congr R k BR (fun S=>∃ J⊆S,J.card≤K ∧
      ∃ v∈residualClosedHole G R (S\J),
        E≤|(∑ y∈residualClosedHole G R (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G R (S\J)).card:ℝ)|) (fun _=>Iff.rfl)]
    exact forest_actual_hole_all_centered_rows G R k D B K hRoom hSmallRow hs hDeg
      (fun x hx y hy hne=>hB x hx y hy hne.symm) p d σ hp hd hδ θs θr ts tr hθs hθr hθD hθB
  have hS : sliceMean R k (fun S=>if BS S then 1 else 0)≤α :=
    forest_hole_size_tail G R k D hk.le hDeg θs ts hθs hθD
  have hBR1 : sliceMean R k (fun S=>if forestHoleRowsBad G R S 1 p E then 1 else 0)≤β := by
    refine (sliceMean_mono R k _ _ ?_).trans hR
    intro S
    by_cases h1 : forestHoleRowsBad G R S 1 p E
    · obtain ⟨J,hJ,h1,v,hv,he⟩ := h1
      have hK' : BR S := ⟨J,hJ,h1.trans hK,v,hv,he⟩
      have h1' : forestHoleRowsBad G R S 1 p E := ⟨J,hJ,h1,v,hv,he⟩
      rw [ite_eq_left h1',ite_eq_left hK']
    · rw [ite_eq_right h1]
      split <;> norm_num
  have hBad : sliceMean R k (fun S=>if ForestGoodHoleRows G R S p E then 0 else 1)≤β := by
    apply forest_actual_single_omission_bad_mass
    refine Eq.mpr (congrArg (·≤β) (forest_slice_indicator_congr R k _ 
      (forestHoleRowsBad G R · 1 p E) (fun _=>Iff.rfl))) hBR1
  have hF := forest_actual_hole_signed_tail G R k D B hk hDeg hB hSmall hStar p d E β t
    hp hE hd ht hMass hBad
  have hMu : |μ-N*Real.exp (-((k:ℝ)/N)*d)|≤N*forestHoleSizeCenterBudget N k D σ :=
    forest_hole_size_mean_center G R k D hk hs hDeg d σ hdn hδ
  have hUnion := forest_slice_union3 R k A BR BS BF (by
    intro S hSS hA
    by_cases hR' : BR S
    · exact Or.inl hR'
    by_cases hS' : BS S
    · exact Or.inr (Or.inl hS')
    by_cases hF' : BF S
    · exact Or.inr (Or.inr hF')
    obtain ⟨J,hJS,hJK,hA⟩ := hA
    have hSz : h≤((residualClosedHole G R S).card:ℝ) := by
      have ha := (abs_le.mp hMu).1
      have hb : -ts<((residualClosedHole G R S).card:ℝ)-μ :=
        (abs_lt.mp (lt_of_not_ge hS')).1
      change h+ts+N*forestHoleSizeCenterBudget N k D σ≤N*Real.exp (-((k:ℝ)/N)*d) at hsize
      linarith only [ha,hb,hsize]
    have hh' := forest_hole_density_omissions_event G R S (mem_powersetCard.mp hSS).1
      D K p E h t hp hE hh ht hDeg hStar hSz hR' (le_of_lt (lt_of_not_ge hF')) J hJS hJK
    exact (not_lt_of_ge hh' hA).elim)
  have hFull := hUnion.trans (add_le_add (add_le_add hR hS) hF)
  refine le_trans ?_ hFull
  unfold sliceMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  by_cases ha : A S
  · exact Eq.le ((ite_eq_left ha).trans (ite_eq_left ha).symm)
  · exact Eq.le ((ite_eq_right ha).trans (ite_eq_right ha).symm)

end
end JSP960.CriticalQuery.FixedSample

