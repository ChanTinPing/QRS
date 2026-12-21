module

public import CriticalQueryTrueResidualForestNativeCoreNormalizedAbsence
public import CriticalQueryTrueResidualForestNativeCoreJanossyLikelihood
@[expose] public section

/-! Lower Janossy likelihood only requires Harris on the physical hole.
It does not need an upper Janson overlap bound. The deleted hole can
only *lower* core intensity at a fixed sampling rate; its new sampling
rate is paid by an explicit length-cap factor. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem forest_slice_mean_hole_map (H : Finset V) (k : ℕ) (u : Finset V→ℝ) :
    sliceMean (univ : Finset H) k (fun F=>u (F.map (forestHoleMap H)))=sliceMean H k u := by
  classical
  let m := forestHoleMap H
  have hU : (univ : Finset H).map m=H := by
    ext x
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩=>hi ▸ i.property,fun hx=>⟨⟨x,hx⟩,rfl⟩⟩
  have hE : ((univ : Finset H).powersetCard k).map (⟨fun F=>F.map m,map_injective m⟩ : Finset H↪Finset V)=
      H.powersetCard k := by
    change (univ.powersetCard k).map (mapEmbedding m).toEmbedding=H.powersetCard k
    rw [←powersetCard_map,hU]
  have hcard := congrArg Finset.card hE
  rw [card_map] at hcard
  unfold sliceMean
  rw [hcard,←hE,sum_map]
  rfl

theorem forest_core_no_hole_exact (G : SimpleGraph V) (H : Finset V) (K : Finset ℕ)
    (k : ℕ) :
    sliceMean (univ : Finset H) k
      (forestSliceNoCore (forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K))=
    sliceMean H k (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun F=>F⊆H))) := by
  rw [←forest_slice_mean_hole_map H k]
  apply congrArg (sliceMean univ k)
  funext S
  let C := forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K
  let m := forestHoleMap H
  have hS : (∀ F∈C,¬F⊆S) ↔
      (∀ F∈(forestCoreCatalogLengths G K).filter (fun F=>F⊆H),¬F⊆S.map m) := by
    rw [←forest_core_catalog_hole_map G H K]
    constructor
    · intro h F hF
      obtain ⟨A,hA,rfl⟩ := mem_map.mp hF
      exact fun hSub=>h A hA ((map_subset_map (f:=m)).mp hSub)
    · intro h F hF
      refine fun hSub=>h (F.map m) ?_ ((map_subset_map (f:=m)).mpr hSub)
      exact mem_map.mpr ⟨F,hF,rfl⟩
  unfold forestSliceNoCore
  by_cases h : ∀ F∈C,¬F⊆S
  · rw [if_pos h,if_pos (hS.mp h)]
  · rw [if_neg h,if_neg (fun hl=>h (hS.mpr hl))]

set_option maxHeartbeats 2250000 in
theorem forest_physical_hole_relative_veto_lower
    (G : SimpleGraph V) (H : Finset V) (K : Finset ℕ) (M k : ℕ)
    (hk : k≤H.card) (hH : 0<H.card)
    (hK : ∀ l∈K,3≤l∧l≤M)
    (q b x qHi : ℝ) (hq : 0≤q) (hb : 0≤b) (hx : 0≤x) (hx1 : x≤1)
    (hCal : qHi=((k:ℝ)/H.card)*(1+x))
    (hhi : 0≤qHi) (hhi1 : qHi≤1/2)
    (hQ : qHi≤q*(1+b)) :
    let Λ := ∑ F∈forestCoreCatalogLengths G K,q^F.card
    let a := (((1+b)^M-1)+2*qHi^3*(1+b)^M)*Λ
    let fail := a+Real.exp (Λ-(k:ℝ)*x^2/8)
    (1-fail)*Real.exp (-Λ)≤sliceMean H k
      (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun F=>F⊆H))) := by
  classical
  intro Λ a fail
  let C := forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K
  let I := ∑ F∈C,qHi^F.card
  have hHi : qHi<1 := by linarith
  have hΛ : 0≤Λ := sum_nonneg (fun F _=>pow_nonneg hq _)
  have h1 : 1≤1+b := by linarith
  have hI : I≤(1+b)^M*Λ := by
    unfold I
    rw [forest_core_hole_weight_exact]
    change (∑ F∈(forestCoreCatalogLengths G K).filter (fun F=>F⊆H),qHi^F.card)≤_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun F _ _=>pow_nonneg hhi _)) ?_
    unfold Λ
    rw [mul_sum]
    apply sum_le_sum
    intro F hF
    have hN := (hK _ (mem_filter.mp hF).2.1).2
    refine (pow_le_pow_left₀ hhi hQ _).trans ?_
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hN) (pow_nonneg hq _)
  have hC (F : Finset H) (hF : F∈C) : 3≤F.card := (hK _ (mem_filter.mp hF).2.1).1
  have hD (F : Finset H) (hF : F∈C) : qHi^F.card<1 := by
    exact pow_lt_one₀ hhi hHi (show F.card≠0 by have := hC F hF; omega)
  have hD' : (∑ F∈C,(qHi^F.card)^2/(1-qHi^F.card))≤2*qHi^3*I := by
    unfold I
    rw [mul_sum]
    apply sum_le_sum
    intro F hF
    have hg : qHi^F.card≤qHi^3 := pow_le_pow_of_le_one hhi (by linarith) (hC F hF)
    have hh : qHi^F.card≤1/2 := by
      refine le_trans ?_ hhi1
      simpa only [pow_one] using pow_le_pow_of_le_one hhi (show qHi≤1 by linarith)
        (show 1≤F.card by have := hC F hF; omega)
    have hP : 0≤qHi^F.card := by positivity
    apply (div_le_iff₀ (sub_pos.mpr (hD F hF))).mpr
    have hj := mul_le_mul_of_nonneg_right hg hP
    have hq' : 0≤qHi^3 := by positivity
    have hh' := mul_nonneg (show 0≤2*(1-qHi^F.card)-1 by linarith)
      (mul_nonneg hq' hP)
    nlinarith only [hj,hh']
  have hP :
      Real.exp (-Λ-a)≤eventProb (bitField qHi hhi hHi.le) (avoids (fun F=>allPresent F) C) := by
    have hJ := (forest_bitfield_relative_janson C (fun F=>F) qHi hhi hHi
        (fun F hF=>by change 0<F.card; exact lt_of_lt_of_le (by decide) (hC F hF))).1
    have hProd := (forest_absence_product_exponential C (fun F=>qHi^F.card) hD).1
    refine (Real.exp_le_exp.mpr ?_).trans (hProd.trans hJ)
    have hm := mul_le_mul_of_nonneg_left hI (show 0≤2*qHi^3 by positivity)
    unfold a
    nlinarith only [hI,hD',hm]
  have hCap : k≤Fintype.card H := by simpa using hk
  have ht0 : 0≤x/4 := by linarith
  have ht1 : x/4≤1 := by linarith
  have hA := (forest_slice_core_absence_from_iid_bounds C k hCap qHi qHi (x/4) (x/4)
    _ 1 hhi hHi.le hhi hHi.le ht0 ht1 ht0 ht1 hP
    (eventProb_le_one _ _)).1
  have hDev := (forest_core_tuned_deviation H.card k hH x hx hx1).2
  rw [←hCal] at hDev
  simp only [Fintype.card_coe] at hA
  have hExp := Real.exp_le_exp.mpr hDev
  have hd := (sub_le_sub_left hExp _).trans hA
  unfold fail
  have hn := Real.add_one_le_exp (-a)
  have he : (1-(a+Real.exp (Λ-(k:ℝ)*x^2/8)))*Real.exp (-Λ)
      ≤ Real.exp (-Λ-a)-Real.exp (-(k:ℝ)*x^2/8) := by
    have h := mul_le_mul_of_nonneg_right hn (Real.exp_nonneg (-Λ))
    rw [←Real.exp_add] at h
    have hw : Real.exp (Λ-(k:ℝ)*x^2/8)*Real.exp (-Λ)=Real.exp (-(k:ℝ)*x^2/8) := by
      rw [←Real.exp_add,show Λ-(k:ℝ)*x^2/8+(-Λ)=-(k:ℝ)*x^2/8 by ring]
    have hw' : -a + -Λ = -Λ-a := by ring
    rw [hw'] at h
    rw [show 1-(a+Real.exp (Λ-(k:ℝ)*x^2/8))= -a+1-Real.exp (Λ-(k:ℝ)*x^2/8) by ring,
      sub_mul,hw]
    exact sub_le_sub_right h _
  exact he.trans (hd.trans_eq (forest_core_no_hole_exact G H K k))

#print axioms forest_physical_hole_relative_veto_lower
end
end JSP960.CriticalQuery.FixedSample

