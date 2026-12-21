module

public import CriticalQueryActualLateNativeCyclicKeyTransport
@[expose] public section

/-! Exact cyclic keys carry no invisible isolated labels. Thus the
existing uniformly placed labelled edge canvas retains the full key. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

def nativeCycleKeyFromPairs (r : ℕ) (E : Finset (Fin r×Fin r)) :
    NativeLabelledCycleBlock r := (E.image Prod.fst,E)

theorem native_cycle_key_vertices_exact (r : ℕ) (K : Finset ℕ)
    (E : Finset (Fin r×Fin r)) :
    nativeCycleKeyFromPairs r (nativeLabelledCycleKey r K E).2=
      nativeLabelledCycleKey r K E := by
  classical
  let G := nativeGraphOfPairs E
  let R := nativeReachFromCatalog r K E
  let D := E.filter (fun e=>e.1∈R ∧ e.2∈R)
  change (D.image Prod.fst,D)=(R,D)
  apply Prod.ext
  · ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp he).2.1
    · intro hx
      obtain ⟨C,hC,y,hy,hr⟩ := (mem_filter.mp hx).2
      have hCycle : forestChordlessCycleSupport G C := (mem_filter.mp hC).2.2
      have hN : ∃ z,G.Adj x z ∧ z∈R := by
        obtain ⟨p⟩ := hr.symm
        cases p with
        | nil =>
          obtain ⟨m,hm,f,hA,hCh,he⟩ := hCycle
          rw [←he] at hy
          obtain ⟨i,_,rfl⟩ := mem_image.mp hy
          have hz : f (i+1)∈C := he ▸ mem_image.mpr ⟨i+1,mem_univ _,rfl⟩
          exact ⟨f (i+1),hA i,mem_filter.mpr ⟨mem_univ _,⟨C,hC,f _,hz,Reachable.rfl⟩⟩⟩
        | cons hA p =>
          exact ⟨_,hA,mem_filter.mpr ⟨mem_univ _,⟨C,hC,y,hy,⟨p.reverse⟩⟩⟩⟩
      obtain ⟨z,hz,hzr⟩ := hN
      exact mem_image.mpr ⟨(x,z),mem_filter.mpr ⟨hz.2.1,hx,hzr⟩,rfl⟩
  · rfl

theorem native_reach_catalog_relabels (r : ℕ) (K : Finset ℕ)
    (E : Finset (Fin r×Fin r)) (e : Equiv.Perm (Fin r)) :
    nativeReachFromCatalog r K (E.image (Prod.map e e))=
      (nativeReachFromCatalog r K E).image e := by
  classical
  let f := nativeGraphOfPairsRelabel E e
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h (s : Finset (Fin r)) : e y∈s.image e↔y∈s :=
    ⟨fun hm=>by obtain ⟨z,hz,he⟩:=mem_image.mp hm; exact (e.injective he) ▸ hz,
      fun h=>mem_image_of_mem _ h⟩
  rw [h]
  unfold nativeReachFromCatalog
  simp only [mem_filter,mem_univ,true_and]
  exact (forest_catalog_reach_iso _ _ f K y).symm

theorem native_cycle_key_edges_relabel (r : ℕ) (K : Finset ℕ)
    (E : Finset (Fin r×Fin r)) (e : Equiv.Perm (Fin r)) :
    (nativeLabelledCycleKey r K (E.image (Prod.map e e))).2=
      (nativeLabelledCycleKey r K E).2.image (Prod.map e e) := by
  classical
  let R := nativeReachFromCatalog r K E
  change (E.image (Prod.map e e)).filter (fun x=>
      x.1∈nativeReachFromCatalog r K (E.image (Prod.map e e))∧
      x.2∈nativeReachFromCatalog r K (E.image (Prod.map e e)))=
    (E.filter (fun x=>x.1∈R∧x.2∈R)).image (Prod.map e e)
  rw [native_reach_catalog_relabels]
  ext x
  constructor
  · intro hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨⟨a,b⟩,hE,hEq⟩ := mem_image.mp h1
    have ha : e a=x.1 := congrArg Prod.fst hEq
    have hb : e b=x.2 := congrArg Prod.snd hEq
    rw [←ha,←hb] at h2
    obtain ⟨⟨u,hu,hUa⟩,v,hv,hVb⟩ := And.intro (mem_image.mp h2.1) (mem_image.mp h2.2)
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hE,e.injective hUa ▸ hu,e.injective hVb ▸ hv⟩,hEq⟩
  · intro hx
    obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp hx
    obtain ⟨he,hA,hB⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ hA,mem_image_of_mem _ hB⟩

#print axioms native_cycle_key_vertices_exact
#print axioms native_cycle_key_edges_relabel
end
end JSP960.CriticalQuery.FixedSample

