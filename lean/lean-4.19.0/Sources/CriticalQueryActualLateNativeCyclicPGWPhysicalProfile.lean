module

public import CriticalQueryActualLateNativeCyclicPGWPoissonCapTransfer
public import CriticalQueryActualLateNativeCyclicPGWCatalogProduction
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

private def nativeOptionFunctionEquiv (L X : Type*) : (Option L→X)≃X×(L→X) :=
  ⟨fun v=>(v none,fun i=>v (some i)),fun v o=>o.elim v.1 v.2,
    fun v=>funext (fun i=>by cases i <;> rfl),
    fun v=>rfl⟩

set_option maxHeartbeats 1700000 in
theorem native_pi_drop_none {L X : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
    (P : Option L→FiniteLaw X) :
    mapLaw (piLaw P) (fun w i=>w (some i))=piLaw (P∘some) := by
  apply eqLaw_of_mass
  funext z
  rw [forest_planted_map_mass_event]
  unfold eventProb
  let e := nativeOptionFunctionEquiv L X
  let T := fun w : Option L→X=>(fun i=>w (some i))=z
  have h (w : Option L→X) :
      @ite ℝ (T w) (Classical.propDecidable _) ((piLaw P).mass w) 0=
        if (e w).2=z then (P none).mass (e w).1*(∏ i,(P (some i)).mass ((e w).2 i)) else 0 := by
    change (@ite ℝ (T w) (Classical.propDecidable _) (∏ j,(P j).mass (w j)) 0)=_
    rw [Fintype.prod_option]
    by_cases hT : T w
    · rw [ite_eq_left hT,ite_eq_left (show (e w).2=z from hT)]
      rfl
    · rw [ite_eq_right hT,ite_eq_right (show (e w).2≠z from hT)]
  have he := Fintype.sum_equiv e _ (fun a=>if a.2=z then
    (P none).mass a.1*(∏ i,(P (some i)).mass (a.2 i)) else 0) h
  change (∑ w,@ite ℝ (T w) (Classical.propDecidable _) ((piLaw P).mass w) 0)=_
  rw [he,Fintype.sum_prod_type]
  simp only [sum_ite_eq',mem_univ,ite_true,←sum_mul,(P none).total,one_mul]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
def nativeCyclicPacketColour (L : ℕ) (C : Finset V) : Option (Fin L) :=
  if h : 4≤C.card ∧ C.card<L+4 then some ⟨C.card-4, by omega⟩ else none

omit [Fintype V] [DecidableEq V] in
theorem native_cyclic_packet_colour_some (L : ℕ) (l : Fin L) (C : Finset V) :
    nativeCyclicPacketColour L C=some l ↔ C.card=l.val+4 := by
  unfold nativeCyclicPacketColour
  by_cases h : 4≤C.card ∧ C.card<L+4
  · rw [dite_eq_left h,Option.some.injEq,Fin.ext_iff]
    change C.card-4=l.val ↔ C.card=l.val+4
    omega
  · rw [dite_eq_right h]
    constructor
    · intro hn; cases hn
    · intro hh
      exact False.elim (h ⟨by omega,by have hL:=l.isLt;omega⟩)

def nativePhysicalCyclicProfile (r L : ℕ) (w : ForestCorePacket V) : Fin L→Option (Fin r) :=
  fun i=>nativePoissonSaturate r
    ((forestCorePacketNonzero w).filter (fun C=>C.card=i.val+4)).card

omit [DecidableEq V] in
private theorem native_cyclic_profile_is_group (W L : ℕ) (w : ForestCorePacket V) :
    nativePhysicalCyclicProfile (W+2) L w=
      fun l=>nativePoissonPhysicalCount (nativeCyclicPacketColour L) W w (some l) := by
  classical
  funext l
  unfold nativePhysicalCyclicProfile nativePoissonPhysicalCount
  congr 1
  have h (C : Finset V) : C∈(univ : Finset (Finset V)).filter (fun C=>C.card=l.val+4) ↔
      nativeCyclicPacketColour L C=some l := by simp [native_cyclic_packet_colour_some]
  have hS := @sum_subtype _ ℕ _ (fun C : Finset V=>nativeCyclicPacketColour L C=some l)
    (inferInstanceAs (Fintype (nativePoissonFibre (nativeCyclicPacketColour (V:=V) L) (some l))))
    _ h (fun C=>(if w C=some 0 then 0 else 1 : ℕ))
  refine Eq.trans ?_ hS
  have hC (C : Finset V) : (if w C=some 0 then 0 else 1 : ℕ)=(if w C≠some 0 then 1 else 0) := by
    by_cases hZ : w C=some 0 <;> simp [hZ]
  simp_rw [hC]
  rw [←card_filter]
  congr 1
  ext C
  simp [forestCorePacketNonzero,and_comm]

theorem native_cyclic_length_physical_rate (G : SimpleGraph V) (r L : ℕ) (l : Fin L) :
    (∑ C : nativePoissonFibre (nativeCyclicPacketColour (V:=V) L) (some l),
       forestCoreNativeActivity G (nativePGWCatalog L) r C.val)=
    ((r:ℝ)/Fintype.card V)^(l.val+4)*(forestCoreCatalogLength G (l.val+4)).card := by
  have h (C : Finset V) : C∈(univ : Finset (Finset V)).filter (fun C=>C.card=l.val+4) ↔
      nativeCyclicPacketColour L C=some l := by simp [native_cyclic_packet_colour_some]
  rw [←sum_subtype _ h]
  classical
  let a := (r:ℝ)/Fintype.card V
  let m := l.val+4
  have hM : m∈nativePGWCatalog L := mem_image.mpr ⟨l.val,mem_range.mpr l.isLt,rfl⟩
  have hEq : (univ.filter (fun C=>C.card=m)).filter
      (fun C=>C∈forestCoreCatalogLengths G (nativePGWCatalog L))=forestCoreCatalogLength G m := by
    ext U
    simp only [forestCoreCatalogLength,forestCoreCatalogLengths,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ⟨h1,_,h2⟩=>⟨h1,h2⟩
    · exact fun ⟨h1,h2⟩=>⟨h1,h1.symm ▸ hM,h2⟩
  change (∑ i∈univ.filter (fun C=>C.card=m),
    forestCoreNativeActivity G (nativePGWCatalog L) r i)=a^m*(forestCoreCatalogLength G m).card
  unfold forestCoreNativeActivity
  rw [←sum_filter,hEq]
  calc
    _ = ∑ _i∈forestCoreCatalogLength G m,a^m :=
      sum_congr rfl (fun i hi=>by rw [(mem_filter.mp hi).2.1])
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 1700000 in
/-- The distribution of the exact physical ring multiplicities has one
total duplicate bill and the summable error in Poisson intensities. -/
theorem native_cyclic_physical_profile_close (G : SimpleGraph V) (r L : ℕ) (hr : 2≤r)
    (μ : ℝ) (hμ : 0≤μ) :
    let K := nativePGWCatalog L
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    let b := fun l : Fin L=>((r:ℝ)/Fintype.card V)^(l.val+4)*(forestCoreCatalogLength G (l.val+4)).card
    EventTVBound (mapLaw P (nativePhysicalCyclicProfile r L)).mass
      (nativeCyclicCanonicalCountLaw r L μ hμ).mass
      ((∑ C,(a C)^2)+√(∑ l,|b l-nativeCyclicLengthIntensity μ l|)) := by
  obtain ⟨W,rfl⟩ : ∃ W,r=W+2 := ⟨r-2,by omega⟩
  intro K a P b
  let f := nativeCyclicPacketColour (V:=V) L
  let c := fun l=>∑ C : nativePoissonFibre f l,a C.val
  let hc := fun l=>sum_nonneg (s:=(univ : Finset (nativePoissonFibre f l))) (fun i _=>
    forest_core_native_activity_nonneg G K (W+2) i.val)
  have h := native_poisson_physical_count_tv f W a (forest_core_native_activity_nonneg G K (W+2))
  dsimp only at h
  have h1 := eventTVBound_pushMass h (fun x l=>x (some l))
  change EventTVBound
    (mapLaw (mapLaw P (nativePoissonPhysicalCount f W)) (fun x l=>x (some l))).mass
    (mapLaw (poiColors c hc W) (fun x (l : Fin L)=>x (some l))).mass _ at h1
  unfold poiColors at h1
  rw [mapLaw_composite,native_pi_drop_none (fun l=>window (c l) (hc l) (W+2))] at h1
  have hProj : (fun x (l : Fin L)=>nativePoissonPhysicalCount f W x (some l))=
      nativePhysicalCyclicProfile (W+2) L := funext (fun x=>(native_cyclic_profile_is_group W L x).symm)
  rw [hProj] at h1
  let d := nativeCyclicLengthIntensity μ (L:=L)
  let hd := native_cyclic_length_intensity_nonneg μ hμ (L:=L)
  let R := depPiLaw (fun l : Fin L=>window (c (some l)) (hc (some l)) (W+2))
  let S := depPiLaw (fun l : Fin L=>window (d l) (hd l) (W+2))
  have h2 : hsq R S≤∑ l : Fin L,|b l-d l| := by
    refine (dep_pi_hsq_le _ _).trans (sum_le_sum (fun l _=>?_))
    have hC : c (some l)=b l := native_cyclic_length_physical_rate G (W+2) L l
    exact (window_hsq_le_abs (c (some l)) (d l) (hc (some l)) (hd l) _).trans_eq
      (congrArg (fun t=>|t-d l|) hC)
  exact eventTVBound_triangle h1 (fun E=>(eventTVBound_hsq R S E).trans (Real.sqrt_le_sqrt h2))

#print axioms native_cyclic_physical_profile_close
end
end JSP960.CriticalQuery.FixedSample
