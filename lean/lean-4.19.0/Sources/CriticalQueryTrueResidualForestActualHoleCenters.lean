module

public import CriticalQueryTrueResidualForestActualHoleSize
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_hypergeom_exp_to_center (N b k : ℕ) (hk : k<N) (hb : 2*b≤N-k)
    (a : ℝ) (ha : 0≤a) (e : ℝ) (hE : |(k:ℝ)*b/N-a|≤e) :
    |(((N-b).choose k:ℕ):ℝ)/(N.choose k:ℝ)-Real.exp (-a)|≤
      (k:ℝ)*(2*((b:ℝ)/((N:ℝ)-k))^2 + ((b:ℝ)*k)/((N:ℝ)*((N:ℝ)-k)))+e := by
  let P := (((N-b).choose k:ℕ):ℝ)/(N.choose k:ℝ)
  have hK : k≤N-b := by omega
  have hP : 0<P := div_pos (by exact_mod_cast Nat.choose_pos hK) (by exact_mod_cast Nat.choose_pos hk.le)
  have hOne : P≤1 := by
    apply (div_le_iff₀ (show 0<(N.choose k:ℝ) by exact_mod_cast Nat.choose_pos hk.le)).mpr
    rw [one_mul]
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le N b)
  have h := forest_hypergeom_avoid_log N b k hk hb
  change |P-Real.exp (-a)|≤_
  rw [←Real.exp_log hP]
  refine (forest_exp_negative_lipschitz _ _ (Real.log_nonpos hP.le hOne) (neg_nonpos.mpr ha)).trans ?_
  rw [show Real.log P-(-a)=(Real.log P+(k:ℝ)*b/N)-( (k:ℝ)*b/N-a) by ring]
  exact (abs_sub _ _).trans (add_le_add h hE)

theorem forest_hole_exclusion_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) (hv : v∈R) :
    (forestHoleExclusion G R v).card=R.card-((R.filter (G.Adj v)).card+1) := by
  have hN : R.filter (G.Adj v)⊆R.erase v := by
    intro x hx
    obtain ⟨hR,hA⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun he=>G.loopless.irrefl v (he ▸ hA),hR⟩
  unfold forestHoleExclusion
  rw [card_sdiff_of_subset hN,card_erase_of_mem hv,Nat.sub_sub,Nat.add_comm 1]

theorem forest_hole_size_mean_center (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D : ℕ) (hk : k<R.card) (hs : 2*(D+1)≤R.card-k)
    (hD : ∀ y∈R,(R.filter (G.Adj y)).card≤D)
    (d σ : ℝ) (hd : 0≤d)
    (hδ : ∀ y∈R,|((R.filter (G.Adj y)).card:ℝ)-d|≤σ) :
    let N := (R.card:ℝ)
    let b := (D:ℝ)+1
    let ρ := (k:ℝ)/N
    let e := (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*(σ+1)
    |sliceMean R k (fun S=>((residualClosedHole G R S).card:ℝ))-N*Real.exp (-ρ*d)|≤N*e := by
  dsimp only
  let N := (R.card:ℝ)
  let b := (D:ℝ)+1
  let ρ := (k:ℝ)/N
  let e := (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*(σ+1)
  let c := Real.exp (-ρ*d)
  have hN : 0<N := by unfold N; exact_mod_cast (by omega : 0<R.card)
  have hNk : 0<N-k := by unfold N; exact sub_pos.mpr (by exact_mod_cast hk)
  have hρ : 0≤ρ := div_nonneg (Nat.cast_nonneg _) hN.le
  have hC (v : V) (hv : v∈R) :
      |(((forestHoleExclusion G R v).card.choose k):ℝ)/(R.card.choose k:ℝ)-c|≤e := by
    let b' := (R.filter (G.Adj v)).card+1
    have hBr : (b':ℝ)≤b := by dsimp [b',b]; exact_mod_cast Nat.add_le_add_right (hD v hv) 1
    have hS : 2*b'≤R.card-k := by dsimp [b']; have := hD v hv; omega
    have hErr : |(k:ℝ)*b'/N-ρ*d|≤ρ*(σ+1) := by
      have he : (k:ℝ)*b'/N-ρ*d=ρ*((b':ℝ)-d) := by unfold ρ; ring
      have hB : |(b':ℝ)-d|≤σ+1 := by
        push_cast [b']
        rw [show ((R.filter (G.Adj v)).card:ℝ)+1-d=((R.filter (G.Adj v)).card:ℝ)-d+1 by ring]
        exact (abs_add_le _ _).trans (add_le_add (hδ v hv) (by norm_num))
      rw [he,abs_mul,abs_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left hB hρ
    rw [forest_hole_exclusion_card G R v hv]
    have hh := forest_hypergeom_exp_to_center R.card b' k hk hS (ρ*d) (mul_nonneg hρ hd) _ hErr
    rw [←neg_mul] at hh
    refine hh.trans ?_
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (Nat.cast_nonneg _) hNk.le) (div_le_div_of_nonneg_right hBr hNk.le) 2) (by norm_num)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBr (Nat.cast_nonneg _)) (mul_nonneg hN.le hNk.le)
  rw [forest_hole_size_exact_mean G R k]
  change |(∑ x∈R,(((forestHoleExclusion G R x).card.choose k):ℝ)/(R.card.choose k:ℝ))-N*c|≤N*e
  rw [show N*c=∑ _∈R,c by simp [N,nsmul_eq_mul],←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hC).trans_eq (by simp [N,nsmul_eq_mul]))

/-- The canonical clean posterior has a slightly smaller roster and at
most K fewer selected positions. Its no-hit exponent changes only by
this explicit error, rather than by a crude union over omissions. -/
theorem forest_hole_rate_perturb (N N' Nmin k m K b D d σ C : ℝ)
    (hNmin : 0<Nmin) (hm : 0≤m) (hmk : m≤k) (hKm : k-m≤K)
    (hN' : Nmin≤N') (hN : N'≤N) (hD : N-N'≤D)
    (hd : 0≤d)
    (hbr : |b-d|≤σ+C) :
    |m*b/N'-k*d/N|≤
      k/Nmin*(σ+C)+d*(K/Nmin+k*D/(N*Nmin)) := by
  have hn' : 0<N' := hNmin.trans_le hN'
  have hn : 0<N := hn'.trans_le hN
  have hk : 0≤k := hm.trans hmk
  have hK : 0≤K := (sub_nonneg.mpr hmk).trans hKm
  have hBig : 0≤D := (sub_nonneg.mpr hN).trans hD
  have hρ : 0≤m/N' := div_nonneg hm hn'.le
  have hρmax : m/N'≤k/Nmin :=
    div_le_div₀ hk hmk hNmin hN'
  have he : m*b/N'-k*d/N =
      (m/N')*(b-d)+d*((m-k)/N'+k*(N-N')/(N*N')) := by
    field_simp [hn'.ne',hn.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hρ]
    exact mul_le_mul hρmax hbr (abs_nonneg _) (div_nonneg hk hNmin.le)
  · rw [abs_mul,abs_of_nonneg hd]
    apply mul_le_mul_of_nonneg_left _ hd
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_of_pos hn',abs_of_nonpos (sub_nonpos.mpr hmk),neg_sub]
      exact div_le_div₀ hK hKm hNmin hN'
    · rw [abs_of_nonneg (div_nonneg (mul_nonneg hk (sub_nonneg.mpr hN)) (mul_nonneg hn.le hn'.le))]
      exact div_le_div₀ (mul_nonneg hk hBig)
        (mul_le_mul_of_nonneg_left hD hk) (mul_pos hn hNmin)
        (mul_le_mul_of_nonneg_left hN' hn.le)

end
end JSP960.CriticalQuery.FixedSample

