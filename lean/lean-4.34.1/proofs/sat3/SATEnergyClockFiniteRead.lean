module

public import SATEnergyActualIncidentPorts
@[expose] public section

/-!
# The finite-read calculus for genuine physical clock histories

A local rule at a fixed sample may read finitely many clock cells.
These lemmas are structural and do not require any rate or stochastic
independence for the histories. Finite incident lists replace hidden
quantification over dummy clause ports.
-/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge

def physicalHistorySupported (w : RootClockWorld) (H : ActualHistory) : Prop :=
  ∀ e t,H e t → rootClauseExists w.1.1 e.1

def ClockFiniteRead (w : RootClockWorld) {A : Sort*} (F : ActualHistory → A) : Prop :=
  ∃ S : Finset (ActualRootPort × ℕ),∀ H K : ActualHistory,
    physicalHistorySupported w H → physicalHistorySupported w K →
      (∀ z∈S,H z.1 z.2 = K z.1 z.2) → F H = F K

namespace ClockFiniteRead
variable {w : RootClockWorld}

theorem const {A : Sort*} (c : A) : ClockFiniteRead w (fun _ => c) :=
  ⟨∅,fun _ _ _ _ _ => rfl⟩

theorem applyCell (e : ActualRootPort) (t : ℕ) : ClockFiniteRead w (fun H => H e t) :=
  ⟨{(e,t)},fun _ _ _ _ h => h (e,t) (Finset.mem_singleton_self _)⟩

theorem map {A B : Sort*} {F : ActualHistory → A} (h : ClockFiniteRead w F) (f : A → B) :
    ClockFiniteRead w (fun H => f (F H)) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun H K hH hK h => congrArg f (hS H K hH hK h)⟩

theorem composeFinite {I : Type*} [Fintype I] {A : I → Sort*} {B : Sort*}
    {F : ActualHistory → ∀ i,A i} (h : ∀ i,ClockFiniteRead w (fun H => F H i))
    (g : (∀ i,A i) → B) :
    ClockFiniteRead w (fun H => g (F H)) := by
  choose S hS using h
  refine ⟨Finset.univ.biUnion S,fun H K hH hK h => ?_⟩
  apply congrArg g
  funext i
  exact hS i H K hH hK (fun z hz => h z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩))

theorem composeTwo {A B C : Sort*} {F : ActualHistory → A} {G : ActualHistory → B}
    (hF : ClockFiniteRead w F) (hG : ClockFiniteRead w G) (f : A → B → C) :
    ClockFiniteRead w (fun H => f (F H) (G H)) := by
  obtain ⟨S,hS⟩ := hF
  obtain ⟨T,hT⟩ := hG
  refine ⟨S∪T,fun H K hH hK h => ?_⟩
  change f (F H) (G H) = f (F K) (G K)
  rw [hS H K hH hK (fun z hz => h z (Finset.mem_union_left _ hz)),
    hT H K hH hK (fun z hz => h z (Finset.mem_union_right _ hz))]

theorem readCavityReq (dst : ActualRootPort) (t : ℕ) (b : Bool) :
    ClockFiniteRead w (fun H => trueCavityReq w H dst.1 dst.2 t b) := by
  let S := (actualIncidentPorts w.1.1 (namedRootPort dst.1 dst.2).1).image (fun e => (e,t))
  refine ⟨S,fun H K hH hK h => ?_⟩
  have hE (e : ActualRootPort) (he : e∈actualIncidentPorts w.1.1 (namedRootPort dst.1 dst.2).1) :
      H e t = K e t := h (e,t) (Finset.mem_image_of_mem _ he)
  apply propext
  change trueCavityReq w H dst.1 dst.2 t b ↔ trueCavityReq w K dst.1 dst.2 t b
  rw [projectedCavityReq w H hH dst t b,projectedCavityReq w K hK dst t b]
  apply or_congr Iff.rfl
  constructor <;> rintro ⟨e,he,hm,hv⟩
  · exact ⟨e,he,hm,hE e he ▸ hv⟩
  · exact ⟨e,he,hm,(hE e he).symm ▸ hv⟩

theorem readVariableReq (v : PhysicalRootVariable) (t : ℕ) (b : Bool) :
    ClockFiniteRead w (fun H => fullTrueVariableReq w H v t b) := by
  let S := (actualIncidentPorts w.1.1 v).image (fun e => (e,t))
  refine ⟨S,fun H K hH hK h => ?_⟩
  have hE (e : ActualRootPort) (he : e∈actualIncidentPorts w.1.1 v) :
      H e t = K e t := h (e,t) (Finset.mem_image_of_mem _ he)
  apply propext
  change fullTrueVariableReq w H v t b ↔ fullTrueVariableReq w K v t b
  rw [projectedVariableReq w H hH v t b,projectedVariableReq w K hK v t b]
  apply or_congr Iff.rfl
  constructor <;> rintro ⟨e,he,hv,hm,hb⟩
  · exact ⟨e,he,hv,hm,hE e he ▸ hb⟩
  · exact ⟨e,he,hv,hm,(hE e he).symm ▸ hb⟩

theorem readFirstClock (req : ActualHistory → BinaryRequests) (r : ℕ)
    (hr : ∀ (t : Fin r) b,ClockFiniteRead w (fun H => req H t.val b)) :
    ClockFiniteRead w (fun H => firstClock r (req H)) := by
  have hx := fun z : Fin r × Bool => hr z.1 z.2
  choose S hS using hx
  refine ⟨Finset.univ.biUnion S,fun H K hH hK h => ?_⟩
  apply firstClock_congr_prefix
  intro t ht b
  let z : Fin r × Bool := (⟨t,ht⟩,b)
  exact hS z H K hH hK (fun k hk => h k (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hk⟩))

theorem readClockBit (req : ActualHistory → BinaryRequests) (r : ℕ) (tie : ℕ → Bool) (fallback : Bool)
    (hr : ∀ (t : Fin r) b,ClockFiniteRead w (fun H => req H t.val b)) :
    ClockFiniteRead w (fun H => clockBit r (req H) tie fallback) := by
  have hx := fun z : Fin r × Bool => hr z.1 z.2
  choose S hS using hx
  refine ⟨Finset.univ.biUnion S,fun H K hH hK h => ?_⟩
  apply clockBit_congr_prefix
  intro t ht b
  let z : Fin r × Bool := (⟨t,ht⟩,b)
  exact hS z H K hH hK (fun k hk => h k (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hk⟩))

end ClockFiniteRead

#print axioms ClockFiniteRead.composeFinite
#print axioms ClockFiniteRead.readCavityReq
#print axioms ClockFiniteRead.readVariableReq
#print axioms ClockFiniteRead.readClockBit
end Response.SATModel.EnergyBridge
