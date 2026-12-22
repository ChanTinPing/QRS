module

public import CriticalQueryTrueResidualForestActualHoleCenters
public import CriticalQueryTrueResidualForestActualHoleAdaptive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_hole_row_mean_center (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) (hv : v∈R) (k m D B K : ℕ)
    (hm : m≤k) (hK : k-m≤K) (hRoom : k<R.card-(D+1))
    (hSmall : 2*D≤R.card-(D+1)-k)
    (hD : ∀ y∈R,(R.filter (G.Adj y)).card≤D)
    (hCodeg : ∀ y∈R,y≠v → (R.filter (fun z=>G.Adj v z ∧ G.Adj y z)).card≤B)
    (d σ : ℝ) (hd : 0≤d) (hδ : ∀ y∈R,|((R.filter (G.Adj y)).card:ℝ)-d|≤σ) :
    let U := forestHoleExclusion G R v
    let N := (R.card:ℝ)
    let N₀ := ((R.card-(D+1):ℕ):ℝ)
    let ρ := (k:ℝ)/N
    let e := (k:ℝ)*(2*((D:ℝ)/(N₀-k))^2+(D:ℝ)*k/(N₀*(N₀-k)))+
      (k:ℝ)/N₀*(σ+((B:ℝ)+1))+d*((K:ℝ)/N₀+(k:ℝ)*((D:ℝ)+1)/(N*N₀))
    |sliceMean U m (fun S=>((forestHoleRow G R S v).card:ℝ))-d*Real.exp (-ρ*d)|≤
      (D:ℝ)*e+σ := by
  dsimp only
  let U := forestHoleExclusion G R v
  let N := (R.card:ℝ)
  let N₀ := ((R.card-(D+1):ℕ):ℝ)
  let ρ := (k:ℝ)/N
  let e := (k:ℝ)*(2*((D:ℝ)/(N₀-k))^2+(D:ℝ)*k/(N₀*(N₀-k)))+
    (k:ℝ)/N₀*(σ+((B:ℝ)+1))+d*((K:ℝ)/N₀+(k:ℝ)*((D:ℝ)+1)/(N*N₀))
  let c := Real.exp (-ρ*d)
  let dv := (R.filter (G.Adj v)).card
  have hU0 : R.card-(D+1)≤U.card := by
    rw [forest_hole_exclusion_card G R v hv]
    have := hD v hv
    omega
  have hU1 : U.card≤R.card := by rw [forest_hole_exclusion_card G R v hv]; exact Nat.sub_le _ _
  have huN : N₀≤(U.card:ℝ) := by dsimp [N₀]; exact_mod_cast hU0
  have hu1 : (U.card:ℝ)≤N := by dsimp [N]; exact_mod_cast hU1
  have hN₀ : 0<N₀ := by dsimp [N₀]; exact_mod_cast (by omega : 0<R.card-(D+1))
  have hN : 0<N := hN₀.trans_le (huN.trans hu1)
  have hρ : 0≤ρ := div_nonneg (Nat.cast_nonneg _) hN.le
  have hPos : 0<N₀-k := by dsimp [N₀]; exact sub_pos.mpr (by exact_mod_cast hRoom)
  have hmU : m<U.card := hm.trans_lt (hRoom.trans_le hU0)
  have hDu : N-(U.card:ℝ)≤(D:ℝ)+1 := by
    have hne : U.card+(dv+1)=R.card := by
      rw [forest_hole_exclusion_card G R v hv]
      dsimp [dv]
      have hn : (R.filter (G.Adj v)).card≤(R.erase v).card := card_le_card (by
        intro x hx
        obtain ⟨hR,hA⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun he=>G.loopless.irrefl v (he ▸ hA),hR⟩)
      rw [card_erase_of_mem hv] at hn
      omega
    have hh : (U.card:ℝ)+(dv:ℝ)+1=N := by dsimp [N]; exact_mod_cast (by omega : U.card+dv+1=R.card)
    have hDv : (dv:ℝ)≤D := by exact_mod_cast hD v hv
    linarith only [hh,hDv]
  have hσ : 0≤σ := (abs_nonneg _).trans (hδ v hv)
  have he0 : 0≤e := by unfold e; positivity
  have hC : 0≤c ∧ c≤1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hd)⟩
  have hAtom (y : V) (hy : y∈R.filter (G.Adj v)) :
      |(((forestHoleExclusion G U y).card.choose m):ℝ)/(U.card.choose m:ℝ)-c|≤e := by
    obtain ⟨hyR,hvY⟩ := mem_filter.mp hy
    have hYv : y≠v := fun he=>G.loopless.irrefl v (he ▸ hvY)
    let dy := (R.filter (G.Adj y)).card
    let byv := (R.filter (fun z=>G.Adj v z∧G.Adj y z)).card
    let z := dy-1-byv
    obtain ⟨hB,hEq⟩:=forest_hole_neighbor_forbidden_size G R v y hv hvY
    have hzD : z≤D := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (hD y hyR))
    have hSmall' : 2*z≤U.card-m := by omega
    have hbr : |(z:ℝ)-d|≤σ+((B:ℝ)+1) := by
      have heq : (z:ℝ)+1+(byv:ℝ)=(dy:ℝ) := by
        have hn : z+1+byv=dy := by
          change (U.filter (G.Adj y)).card+1+byv=dy at hB
          dsimp [z]
          omega
        exact_mod_cast hn
      have hb' : (byv:ℝ)≤B := by dsimp [byv]; exact_mod_cast hCodeg y hyR hYv
      have hE : |(dy:ℝ)-d|≤σ := hδ y hyR
      have hh : (z:ℝ)-d=((dy:ℝ)-d)-(1+(byv:ℝ)) := by linarith only [heq]
      rw [hh]
      exact (abs_sub _ _).trans (add_le_add hE (by rw [abs_of_nonneg (by positivity)]; linarith only [hb']))
    have hKm : (k:ℝ)-(m:ℝ)≤K := sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : k≤K+m))
    have hE' := forest_hole_rate_perturb N (U.card:ℝ) N₀ k m K z ((D:ℝ)+1) d σ ((B:ℝ)+1)
      hN₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) hKm huN hu1 hDu hd hbr
    have he : (m:ℝ)*z/(U.card:ℝ)-ρ*d=(m:ℝ)*z/(U.card:ℝ)-(k:ℝ)*d/N := by
      unfold ρ; ring
    rw [←he] at hE'
    have hErr := hE'
    have hH := forest_hypergeom_exp_to_center U.card z m hmU hSmall' (ρ*d) (mul_nonneg hρ hd) _ hErr
    rw [←neg_mul] at hH
    change (forestHoleExclusion G U y).card=U.card-z at hEq
    rw [hEq]
    refine hH.trans ?_
    change (m:ℝ)*(2*((z:ℝ)/((U.card:ℝ)-m))^2+(z:ℝ)*m/((U.card:ℝ)*((U.card:ℝ)-m)))+_≤e
    rw [←add_assoc]
    apply add_le_add_left
    apply add_le_add_left
    apply mul_le_mul (by exact_mod_cast hm) _ _ (Nat.cast_nonneg _)
    · have hz : (z:ℝ)≤D := by exact_mod_cast hzD
      have hmk : (m:ℝ)≤k := by exact_mod_cast hm
      have hDen : N₀-k≤(U.card:ℝ)-m := sub_le_sub huN hmk
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg (Nat.cast_nonneg _) (hPos.le.trans hDen))
          (div_le_div₀ (Nat.cast_nonneg _) hz hPos hDen) 2) (by norm_num)
      · exact div_le_div₀ (by positivity)
          (mul_le_mul hz hmk (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_pos hN₀ hPos)
          (mul_le_mul huN hDen hPos.le (Nat.cast_nonneg _))
    · have hMu : 0<(U.card:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmU)
      have hu : 0<(U.card:ℝ) := hN₀.trans_le huN
      positivity
  rw [forest_hole_row_slice_mean G R U v m]
  have hsum : |(∑ y∈R.filter (G.Adj v),(((forestHoleExclusion G U y).card.choose m):ℝ))/
        (U.card.choose m:ℝ)-(dv:ℝ)*c|≤(dv:ℝ)*e := by
    rw [sum_div,show (dv:ℝ)*c=∑ _∈R.filter (G.Adj v),c by simp [dv,nsmul_eq_mul],←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hAtom).trans_eq (by simp [dv,nsmul_eq_mul]))
  change |(∑ y∈R.filter (G.Adj v),(((forestHoleExclusion G U y).card.choose m):ℝ))/
        (U.card.choose m:ℝ)-d*c|≤_
  let a := (∑ y∈R.filter (G.Adj v),(((forestHoleExclusion G U y).card.choose m):ℝ))/(U.card.choose m:ℝ)
  change |a-d*c|≤_
  rw [show a-d*c=(a-(dv:ℝ)*c)+((dv:ℝ)-d)*c by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD v hv) he0)
  · rw [abs_mul,abs_of_nonneg hC.1]
    exact (mul_le_mul (hδ v hv) hC.2 hC.1 hσ).trans_eq (mul_one _)

end
end JSP960.CriticalQuery.FixedSample

