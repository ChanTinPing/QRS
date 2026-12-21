module

public import CriticalQueryActualLateNativeReferenceForestPinsInside
public import CriticalQueryActualLateNativeReferenceCyclicPin
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_reference_directed_inside_card (r : ℕ)
    (D : Finset (Fin r)) (x : Finset (Fin r)→Bool) :
    ((nativeReferenceCycleBitsRead r x).filter (fun e=>e.1∈D∧e.2∈D)).card=
      2*((D.powersetCard 2).filter (fun e=>x e=true)).card := by
  classical
  let E := (nativeReferenceCycleBitsRead r x).filter (fun e=>e.1∈D∧e.2∈D)
  let U := (D.powersetCard 2).filter (fun e=>x e=true)
  let f : Fin r×Fin r→Finset (Fin r) := fun u=>{u.1,u.2}
  have hf : E.toSet.MapsTo f U := by
    rintro ⟨a,b⟩ h
    change (a,b)∈E at h
    obtain ⟨he,ha,hb⟩ := mem_filter.mp h
    obtain ⟨hn,hx⟩ := (native_reference_cycle_pairs_mem r x a b).mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [f,insert_subset,ha,hb],by simp [f,hn]⟩,hx⟩
  have hF (s : Finset (Fin r)) (hs : s∈U) : (E.filter (fun e=>f e=s)).card=2 := by
    obtain ⟨hD,hCard⟩ := mem_powersetCard.mp (mem_filter.mp hs).1
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hCard
    have ha : a∈D := hD (he ▸ mem_insert_self _ _)
    have hb : b∈D := hD (he ▸ mem_insert_of_mem (mem_singleton_self _))
    have hx := (mem_filter.mp hs).2
    rw [he] at hx
    have hba : ({b,a}:Finset (Fin r))={a,b} := by ext j; simp [or_comm]
    have hab₀ : (a,b)≠(b,a) := fun h=>hab (congrArg Prod.fst h)
    have hSet : E.filter (fun e=>f e=s)={(a,b),(b,a)} := by
      ext ⟨u,v⟩
      simp only [E,mem_filter,mem_insert,mem_singleton,native_reference_cycle_pairs_mem,f,he,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨huv,_⟩,_,_⟩,h⟩
        have hu : u=a∨u=b := by
          have hu : u∈({a,b}:Finset (Fin r)) := h ▸ mem_insert_self _ _
          simpa using hu
        have hv : v=a∨v=b := by
          have hv : v∈({a,b}:Finset (Fin r)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          simpa using hv
        rcases hu with hu|hu <;> rcases hv with hv|hv
        · exact False.elim (huv (hu.trans hv.symm))
        · exact Or.inl ⟨hu,hv⟩
        · exact Or.inr ⟨hu,hv⟩
        · exact False.elim (huv (hu.trans hv.symm))
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨⟨⟨hab,hx⟩,ha,hb⟩,rfl⟩
        · exact ⟨⟨⟨hab.symm,hba.symm ▸ hx⟩,hb,ha⟩,hba⟩
    rw [hSet]
    simp [hab₀]
  change E.card=2*U.card
  rw [card_eq_sum_card_fiberwise hf,sum_congr rfl hF,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem native_reference_closed_cycle_key_pin_mass
    (r : ℕ) (K : Finset ℕ) (x : Finset (Fin r)→Bool) (q : ℝ)
    (hq : 0≤q) (h1 : q≤1) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r x)
    let N := (univ : Finset (Fin r))
    let k := (N\C.1).card
    let F := C.2.card/2
    eventProb (bitField (E:={e : Finset (Fin r) // e∉nativeCoreHoleEdges N C.1}) q hq h1)
      (native_reference_closed_pins N C.1 x)=
      q^F*(1-q)^(r.choose 2-k.choose 2-F) := by
  intro C N k F
  have hex := native_reference_closed_pins_mass_inside N C.1 (subset_univ _) x
    (native_reference_closed_pins_at_key r K x) q hq h1
  have he := native_reference_directed_inside_card r C.1 x
  have hF : ((C.1.powersetCard 2).filter (fun e=>x e=true)).card=F := by
    change C.2.card=2*((C.1.powersetCard 2).filter (fun e=>x e=true)).card at he
    unfold F
    omega
  dsimp only at hex
  rw [hF,card_univ,Fintype.card_fin] at hex
  exact hex

#print axioms native_reference_closed_cycle_key_pin_mass
end
end JSP960.CriticalQuery.FixedSample
