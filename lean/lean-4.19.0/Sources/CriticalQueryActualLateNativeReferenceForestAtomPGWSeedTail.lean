module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWPoissonMean
public import CriticalQueryActualLateNativeCyclicPGWCanonical
public import CriticalQueryRareActiveTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

private theorem native_pgw_map_projection {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (p : I→FiniteLaw X) (i : I) :
    mapLaw (piLaw p) (fun w=>w i)=p i := by
  apply eqLaw_of_mass
  funext x
  rw [forest_planted_map_mass_event]
  exact (forest_packet_coordinate_event p i (fun y=>y=x)).trans
    (native_eventProb_atom_mass (p i) x)

theorem native_cyclic_seed_count_upper {r L : ℕ} (w : Fin L→Option (Fin r)) :
    ((nativeCyclicCanonicalSeedList w).sum:ℝ)≤
      ∑ i : Fin L, ((i.val+4:ℕ):ℝ)*(decodeWindow (w i):ℝ) := by
  unfold nativeCyclicCanonicalSeedList
  rw [List.sum_flatten,List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  cases hi : w i with
  | none => simp [hi,decodeWindow]; positivity
  | some a => simp [hi,decodeWindow,Nat.cast_mul,mul_comm]

theorem native_cyclic_length_sum_mean (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) (L : ℕ) :
    (∑ i : Fin L, ((i.val+4:ℕ):ℝ)*nativeCyclicLengthIntensity μ i)≤1/(2*(1-μ)) := by
  have hRow (i : Fin L) : ((i.val+4:ℕ):ℝ)*nativeCyclicLengthIntensity μ i≤μ^i.val/2 := by
    unfold nativeCyclicLengthIntensity
    have h4 : 0<((i.val+4:ℕ):ℝ) := by positivity
    have hId : ((i.val+4:ℕ):ℝ)*(μ^(i.val+4)/(2*((i.val+4:ℕ):ℝ)))=μ^(i.val+4)/2 := by
      field_simp; ring
    rw [hId]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hμ _) (pow_le_one₀ hμ hμ1.le)
  refine (sum_le_sum (fun i _=>hRow i)).trans ?_
  rw [←sum_div,Fin.sum_univ_eq_sum_range]
  have hGeom : (∑ i∈range L, μ^i)≤1/(1-μ) := by
    apply (le_div_iff₀ (sub_pos.mpr hμ1)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hμ _)
  exact (div_le_div_of_nonneg_right hGeom (by norm_num)).trans_eq (by field_simp [show 1-μ≠0 by linarith]; ring)

theorem native_cyclic_seed_mean (r L : ℕ) (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) :
    pathMean (nativeCyclicCanonicalCountLaw r L μ hμ)
      (fun w=>((nativeCyclicCanonicalSeedList w).sum:ℝ))≤1/(2*(1-μ)) := by
  let P := nativeCyclicCanonicalCountLaw r L μ hμ
  let F (i : Fin L) := ((i.val+4:ℕ):ℝ)
  let P₀ (i : Fin L) := window (nativeCyclicLengthIntensity μ i)
    (native_cyclic_length_intensity_nonneg μ hμ i) r
  have hMarg (i : Fin L) :
      pathMean P (fun w=>(decodeWindow (w i):ℝ))≤nativeCyclicLengthIntensity μ i := by
    have hh := pathMean_mapLaw P (fun w=>w i) (fun x=>(decodeWindow x:ℝ))
    have hMap : mapLaw P (fun w=>w i)=P₀ i := native_pgw_map_projection P₀ i
    rw [hMap] at hh
    exact hh.symm.trans_le (native_poisson_window_mean _ _ r)
  calc
    _ ≤ pathMean P (fun w=>∑ i,F i*(decodeWindow (w i):ℝ)) := by
      unfold pathMean
      exact sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (native_cyclic_seed_count_upper w) (P.nonneg _))
    _ = ∑ i,F i*pathMean P (fun w=>(decodeWindow (w i):ℝ)) := by
      unfold pathMean
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro w _
      ring
    _ ≤ _ := (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hMarg i) (by positivity : 0≤F i))).trans
      (native_cyclic_length_sum_mean μ hμ hμ1 L)

theorem native_cyclic_seed_window_overflow (r L : ℕ) (hr : 0<r) (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) :
    eventProb (nativeCyclicCanonicalCountLaw r L μ hμ) (fun w=>∃ i,w i=none)≤(1/(2*(1-μ)))/(r:ℝ) := by
  let P₀ (i : Fin L) := window (nativeCyclicLengthIntensity μ i)
    (native_cyclic_length_intensity_nonneg μ hμ i) r
  have hLoc (i : Fin L) : eventProb (P₀ i) (fun x=>x=none)≤nativeCyclicLengthIntensity μ i/(r:ℝ) := by
    have hp := finite_predictable_markov (P₀ i) (fun x=>x=none)
      (fun x=>(decodeWindow x:ℝ)) (r:ℝ) (by exact_mod_cast hr) (fun _=>Nat.cast_nonneg _)
      (by intro x hx; simp [hx,decodeWindow])
    have he : probability (P₀ i) (fun x=>x=none)=eventProb (P₀ i) (fun x=>x=none) := rfl
    rw [he] at hp
    exact hp.trans (div_le_div_of_nonneg_right (native_poisson_window_mean _ _ _) (by positivity))
  have hU := eventProb_union_le (piLaw P₀) (univ : Finset (Fin L)) (fun i w=>w i=none)
  simp only [mem_univ,true_and] at hU
  refine hU.trans (le_trans (b:=∑ i : Fin L,nativeCyclicLengthIntensity μ i/(r:ℝ)) ?_ ?_)
  · apply sum_le_sum
    intro i _
    exact (forest_packet_coordinate_event P₀ i (fun x=>x=none)).trans_le (hLoc i)
  · rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hShape (i : Fin L) : (1:ℝ)≤((i.val+4:ℕ):ℝ) := by
      push_cast
      have hj : (0:ℝ)≤(i.val:ℝ) := Nat.cast_nonneg _
      linarith only [hj]
    apply (sum_le_sum (g:=fun i : Fin L=>((i.val+4:ℕ):ℝ)*nativeCyclicLengthIntensity μ i)
      (fun i _=>le_mul_of_one_le_left (native_cyclic_length_intensity_nonneg μ hμ i) (hShape i))).trans
    exact native_cyclic_length_sum_mean μ hμ hμ1 L


#print axioms native_cyclic_seed_mean
#print axioms native_cyclic_seed_window_overflow
end
end JSP960.CriticalQuery.FixedSample
