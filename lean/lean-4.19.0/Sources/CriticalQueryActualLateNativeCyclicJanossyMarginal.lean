module

public import CriticalQueryActualLateNativeCyclicTapePlacement
public import CriticalQueryTrueResidualForestNativeCoreJanossyCompare
public import CriticalQueryTrueResidualForestNativeCorePlantedActualPacketLaw
@[expose] public section

/-! Transfer the physical Janossy lower likelihood directly to the
labelled cyclic readout. The genuine true law is not charged a separate
unfinished-tape event: the good-atom lower comparison suffices. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section

variable {S Z A : Type*} [Fintype S] [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

theorem native_labelled_push_kernel_mass_on_good
    (P : FiniteLaw S) (f : S→Z) (K : S→FiniteLaw A) (J : Z→FiniteLaw A)
    (z : Z) (a : A)
    (h : ∀ x,f x=z→0<P.mass x→K x=J z) :
    (applyFiniteRandomKernel P (fun x=>mapLaw (K x) (fun a=>(f x,a)))).mass (z,a)=
      (mapLaw P f).mass z*(J z).mass a := by
  classical
  have hMass (P : FiniteLaw S) (K : S→FiniteLaw (Z×A)) :
      (applyFiniteRandomKernel P K).mass (z,a)=∑ x,P.mass x*(K x).mass (z,a) := by
    have hh := forest_path_mean_apply_finite_kernel P K (fun p=>if p=(z,a) then (1:ℝ) else 0)
    have atom (L : FiniteLaw (Z×A)) :
        pathMean L (fun p=>if p=(z,a) then (1:ℝ) else 0)=L.mass (z,a) := by
      unfold pathMean
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
    simp only [atom] at hh
    exact hh
  rw [hMass]
  unfold mapLaw pushMass
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  have hp (a0 : A) :
      (∑ y,if (f x,y)=(z,a0) then (K x).mass y else 0)=
        (if f x=z then (K x).mass a0 else 0) := by
    by_cases hx : f x=z
    · simp [hx,Prod.mk.injEq,Finset.sum_ite_eq']
    · simp [hx,Prod.mk.injEq]
  change P.mass x*(∑ y,if (f x,y)=(z,a) then (K x).mass y else 0)=
    (if f x=z then P.mass x else 0)*(J z).mass a
  rw [hp]
  by_cases hx : f x=z
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hM : 0<P.mass x
    · rw [h x hx hM]
    · rw [le_antisymm (le_of_not_gt hM) (P.nonneg x),zero_mul,zero_mul]
  · rw [ite_eq_right hx,ite_eq_right hx,mul_zero,zero_mul]

theorem native_kernel_first_record_second
    (P : FiniteLaw S) (f : S→Z) (K : S→FiniteLaw A) :
    mapLaw (applyFiniteRandomKernel P (fun x=>mapLaw (K x) (fun a=>(f x,a)))) Prod.snd=
      applyFiniteRandomKernel P K := by
  apply finite_law_eq_of_path_means
  intro u
  rw [pathMean_mapLaw,forest_path_mean_apply_finite_kernel,forest_path_mean_apply_finite_kernel]
  congr 1
  funext x
  rw [pathMean_mapLaw]
  rfl

theorem native_map_join_snd {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (P : FiniteLaw S) (K : S→FiniteLaw A) :
    mapLaw (join P K) Prod.snd=applyFiniteRandomKernel P K := rfl

theorem native_key_product_fail_mass {S A : Type*} [Fintype S] [Fintype A]
    (P : FiniteLaw S) (K : S→FiniteLaw A) (good : S→Prop) :
    failMass (join P K) (fun z=>good z.1)=failMass P good := by
  classical
  unfold failMass
  rw [sum_filter,sum_filter]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  by_cases hs : good s
  · simp only [hs,not_true_eq_false,ite_false,sum_const_zero]
  · simp only [hs,not_false_eq_true,ite_true,join,←mul_sum,(K s).total,mul_one]

theorem native_good_atom_kernel_marginal
    (P : FiniteLaw S) (f : S→Z) (U : S→FiniteLaw A) (Q : FiniteLaw Z) (J : Z→FiniteLaw A)
    (e : ℝ) (he : 0≤e) (good : Z→Prop)
    (hGood : ∀ z,good z→(1-e)*Q.mass z≤(mapLaw P f).mass z)
    (hSame : ∀ x z,good z→f x=z→0<P.mass x→U x=J z) :
    EventTVBound (applyFiniteRandomKernel P U).mass (applyFiniteRandomKernel Q J).mass
      (e+failMass Q good) := by
  classical
  let P' := applyFiniteRandomKernel P (fun x=>mapLaw (U x) (fun a=>(f x,a)))
  let Q' := join Q J
  have hLower (p : Z×A) (hp : good p.1) : (1-e)*Q'.mass p≤P'.mass p := by
    obtain ⟨z,a⟩ := p
    have hJ : P'.mass (z,a)=(mapLaw P f).mass z*(J z).mass a :=
      native_labelled_push_kernel_mass_on_good P f U J z a
        (fun x=>hSame x z hp)
    rw [hJ]
    change (1-e)*(Q.mass z*(J z).mass a)≤_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hGood z hp) ((J z).nonneg a)
  have hTV := eventTV_of_lower_likelihood_on_plant P' Q' (fun z=>good z.1) e he hLower
  have hproj := eventTVBound_pushMass hTV Prod.snd
  change EventTVBound (mapLaw P' Prod.snd).mass (mapLaw Q' Prod.snd).mass _ at hproj
  have hp : mapLaw P' Prod.snd=applyFiniteRandomKernel P U := native_kernel_first_record_second P f U
  rw [hp,show mapLaw Q' Prod.snd=applyFiniteRandomKernel Q J from rfl,native_key_product_fail_mass Q J good] at hproj
  exact hproj

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3000000 in
theorem native_labelled_cyclic_janossy_marginal_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset ℕ) (r : ℕ)
    (hr : r≤Fintype.card V) (hr0 : 0<r) (d : V) (n : ℕ)
    (η ν : ℝ) (hη : 0≤η) (hη1 : η≤1) (hν : 0≤ν) :
    let Q := forestCorePlantedDecoratedTapeLaw G (forestCoreNativeActivity G K r)
      (forest_core_native_activity_nonneg G K r) r hr n
    let good := ForestCoreJanossyGood G K r hr n η ν
    EventTVBound
      (mapLaw (nativeHostHoleLabelledLaw G univ r (by simpa using hr) d)
        (nativeLabelledCycleKey r K)).mass
      (applyFiniteRandomKernel Q (nativeCyclicTapeKeyPlacement G r hr d n)).mass
      (η+ν+failMass Q good) := by
  classical
  intro Q good
  let P := retainedSliceLaw (univ : Finset V) r (by simpa using hr)
  let f := fun X : Finset V=>
    let w := forestCorePacketRead G K X
    (w,forestPlantedEagerTape G (forestCorePacketCursor r hr w) X n)
  let u := fun X : Finset V=>mapLaw (uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d X))
    (nativeLabelledCycleKey r K)
  let J := nativeCyclicTapeKeyPlacement G r hr d n
  have hGood (X : Finset V) (z : ForestCorePacket V×Path (Arrival (V:=V)) n)
      (hz : good z) (he : f X=z) (hx : 0<P.mass X) : u X=J z := by
    have hMem : X∈(univ : Finset V).powersetCard r := by
      by_contra h
      exact hx.ne' (ite_eq_right h)
    have hCard := (mem_powersetCard.mp hMem).2
    obtain ⟨B,S,h1,h2,hBS,hDis,hS,hSS,hClose,_⟩ := hz
    have hh : active (forestPlantedTapeEnd G
      (forestCorePacketCursor r hr (f X).1) n (f X).2).state.queue=[] := by
      rw [he]
      exact hClose
    exact he ▸ native_key_of_uniform_ordinal_sample G K X d r hCard hr n hh
  have hP : mapLaw P f=forestCoreActualDecoratedTapeLaw G K r hr n := rfl
  have hLower (z : ForestCorePacket V×Path (Arrival (V:=V)) n) (hG : good z) :
      (1-(η+ν))*Q.mass z≤(mapLaw P f).mass z := by
    rw [hP]
    exact forest_core_literal_decorated_census_good_atom G K r hr hr0 n η ν hη hη1 hν z hG
  have hTV := native_good_atom_kernel_marginal P f u Q J (η+ν) (add_nonneg hη hν) good hLower hGood
  have ha : applyFiniteRandomKernel P u=
      mapLaw (nativeHostHoleLabelledLaw G univ r (by simpa using hr) d) (nativeLabelledCycleKey r K) := by
    unfold nativeHostHoleLabelledLaw nativeHostHoleOrdinalLaw
    rw [forest_apply_kernel_map_input]
    apply finite_law_eq_of_path_means
    intro g
    rw [pathMean_mapLaw,forest_path_mean_apply_finite_kernel,forest_path_mean_apply_finite_kernel]
    congr 1
    funext X
    exact pathMean_mapLaw _ _ _
  rw [ha] at hTV
  exact hTV

#print axioms native_labelled_cyclic_janossy_marginal_tv
end
end JSP960.CriticalQuery.FixedSample

