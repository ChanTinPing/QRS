module

public import CriticalQueryTrueResidualForestNativeCoreIntensity
public import CriticalQueryTrueResidualForestNativeRingDecay
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4100000 in
theorem native_cyclic_perron_long_intensity_l1
    [Nonempty V] (G : SimpleGraph V) (q lam : ℝ) (φ : V→ℝ)
    (hq : 0≤q) (hlam : 0<lam) (hφ : ∀x,0<φ x)
    (hev : ∀x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (b c D δ E F₃ μ z : ℝ) (hb : 0≤b) (hc : 0≤c) (hD0 : 0≤D)
    (hδ : 0≤δ) (hδ1 : δ<1) (hE : 0≤E) (hF₃ : 0≤F₃)
    (hμ : 0≤μ) (h1 : z<1) (ha : q*lam≤z) (hμz : μ≤z)
    (I : Finset ℕ) (M : ℕ) (hI : I⊆range M) (hMin : ∀j∈I,5≤j) :
    let P := forestPerronTransition (forestAdjMatrix G) lam φ
    let w := forestPerronMass φ
    (∀ x y,P x y≤b) →
    (∀ x,(∑ y,if G.Adj x y then (1:ℝ) else 0)≤D) →
    (∀x y : V,x≠y→∀ j≥2,forestKernelIterate univ P (forestPointAtom y) j x≤c) →
    (∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) →
    (∀ j,3≤j→forestWalkTrace univ P j≤1+F₃) →
    forestWalkTrace univ P 6-1≤E →
    let Z := b*(1+F₃)+(Fintype.card V:ℝ)*D*c^2
    (∑ j∈I,|q^(j+1)*(forestCoreCatalogLength G (j+1)).card-μ^(j+1)/(2*((j:ℝ)+1))|)≤
      (E/(1-Real.sqrt δ)+|q*lam-μ|/(1-z)+Z/(1-z)^2)/2 := by
  intro P w hCap hD hLong hL2 hTrace hSix Z
  have hA (x y : V) : 0≤forestAdjMatrix G x y := by unfold forestAdjMatrix; split <;> norm_num
  have hSym (x y : V) : forestAdjMatrix G x y=forestAdjMatrix G y x := by
    by_cases h : G.Adj x y
    · simp [forestAdjMatrix,h,h.symm]
    · have hh : ¬G.Adj y x := fun h'=>h h'.symm
      simp [forestAdjMatrix,h,hh]
  obtain ⟨hP,hRow,hDB,hStat,hw,hwt⟩ :=
    forest_perron_transition_good (forestAdjMatrix G) lam φ hA hSym hlam hφ hev
  let C := fun j : ℕ=>(2*(j:ℝ))*(q^j*(forestCoreCatalogLength G j).card)
  have hC (j : ℕ) (hj:j∈I) :
      |C (j+1)-(q*lam)^(j+1)|≤
        (Real.sqrt (δ^(j+1-6))*E+Z*((j:ℝ)+1)^2)*z^(j+1) := by
    have hj' := hMin j hj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0<j by omega).ne'
    have hR := forest_induced_ring_sharp_relative G P w b c D δ E F₃ hδ hb hc hP hCap hD hLong
      hRow hStat hw hwt hDB hL2 hTrace hF₃ hSix (m+1) (by omega)
    have hZ : |(∑ g : Fin (m+2)→V,if forestInducedTape G g then forestCyclicTapeWeight P g else 0)-1|≤
        Real.sqrt (δ^(m+2-6))*E+Z*((((m+1:ℕ):ℝ)+1)^2) := by
      refine hR.trans_eq ?_
      change _=_
      push_cast
      ring
    have h := forest_core_catalog_intensity_from_ring G lam φ hlam (fun x=>(hφ x).ne')
      m (by omega) q _ hq hZ
    generalize hjj : m+1=j at h hZ ⊢
    have hh : m+2=j+1 := by omega
    have h'' : |q^(j+1)*(forestCoreCatalogLength G (j+1)).card-(q*lam)^(j+1)/(2*((j:ℝ)+1))|≤
      (q*lam)^(j+1)/(2*((j:ℝ)+1))*(Real.sqrt (δ^(j+1-6))*E+Z*((j:ℝ)+1)^2) := by
      rw [hh] at h
      push_cast at h
      exact h
    have hd : 0≤2*((j:ℝ)+1) := by positivity
    have ht := mul_le_mul_of_nonneg_left h'' hd
    have hdiff : C (j+1)-(q*lam)^(j+1)
        = (2*((j:ℝ)+1))*(q^(j+1)*(forestCoreCatalogLength G (j+1)).card-
          (q*lam)^(j+1)/(2*((j:ℝ)+1))) := by
      unfold C
      push_cast
      field_simp
      ring
    rw [show m.succ=j from hjj,hdiff,abs_mul,abs_of_nonneg hd]
    have hU : (q*lam)^(j+1)≤z^(j+1) := pow_le_pow_left₀ (by positivity) ha _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hU (by unfold Z; positivity))
    refine ht.trans_eq ?_
    field_simp
    all_goals first | exact Or.inl (by ring) | ring
  have h := forest_cycle_decaying_intensity_total_budget C (q*lam) μ z δ E Z (by positivity)
    hμ ha hμz h1 hδ hδ1 hE (by unfold Z; positivity) I M hI hMin hC
  have hEq (j : ℕ) : |q^(j+1)*(forestCoreCatalogLength G (j+1)).card-μ^(j+1)/(2*((j:ℝ)+1))|=
      |C (j+1)-μ^(j+1)|/((j:ℝ)+1)/2 := by
    have hj : 0<(j:ℝ)+1 := by positivity
    have hD : q^(j+1)*(forestCoreCatalogLength G (j+1)).card-μ^(j+1)/(2*((j:ℝ)+1))=
        (C (j+1)-μ^(j+1))/(2*((j:ℝ)+1)) := by
      unfold C
      push_cast
      field_simp
      ring
    rw [hD,abs_div,abs_of_pos (show 0<2*((j:ℝ)+1) by positivity)]
    field_simp
    exact Or.inl (by ring)
  simp_rw [hEq,←sum_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

#print axioms native_cyclic_perron_long_intensity_l1
end
end JSP960.CriticalQuery.FixedSample

