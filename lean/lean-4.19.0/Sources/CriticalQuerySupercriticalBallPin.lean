module

public import CriticalQuerySupercriticalFixedDepthBallMass
public import CriticalQuerySeededReferencePins
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_reference_ball_ignores_root_bits
    (R S : Finset V) (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆S)
    (x y : Finset V→Bool) (hxy : ∀ e,e∉Z→x e=y e) (d : ℕ) :
    nativePeelBall (referenceRosterGraph R x) d S=nativePeelBall (referenceRosterGraph R y) d S := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [nativePeelBall,Function.iterate_succ_apply']
    unfold nativePeelBall at ih
    rw [ih]
    let B := (nativePeelExpand (referenceRosterGraph R y))^[d] S
    change nativePeelExpand (referenceRosterGraph R x) B=nativePeelExpand (referenceRosterGraph R y) B
    have hB : S⊆B := native_peel_ball_contains (referenceRosterGraph R y) d S
    ext v
    by_cases hv : v∈B
    · simp [nativePeelExpand,hv]
    · simp only [nativePeelExpand,mem_union,hv,false_or,mem_biUnion,nativePeelNeighbours,mem_filter,mem_univ,true_and]
      have hbit (u : V) : x {u,v}=y {u,v} :=
        hxy _ (fun H=>hv (hB (hZ _ H (mem_insert_of_mem (mem_singleton_self _)))))
      constructor <;> rintro ⟨u,hu,huR,hvR,hne,huv⟩
      · exact ⟨u,hu,huR,hvR,hne,(hbit u).symm.trans huv⟩
      · exact ⟨u,hu,huR,hvR,hne,(hbit u).trans huv⟩

theorem native_reference_ball_event_pin_factor
    (R S : Finset V) (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆S)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) (A : (↥Z→Bool)→Prop) (d : ℕ) (B : Finset V→Prop) :
    let P := bitField (E:=Finset V) q hq h1
    eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ B (nativePeelBall (referenceRosterGraph R x) d S))=
      eventProb (bitField (E:=↥Z) q hq h1) A *
        eventProb P (fun x=>B (nativePeelBall (referenceRosterGraph R x) d S)) := by
  dsimp only
  let P := bitField (E:=Finset V) q hq h1
  let ext (z : {e // e∉Z}→Bool) (e : Finset V) : Bool := if he : e∉Z then z ⟨e,he⟩ else false
  let C (z : {e // e∉Z}→Bool) := B (nativePeelBall (referenceRosterGraph R (ext z)) d S)
  have hObs (x : Finset V→Bool) : B (nativePeelBall (referenceRosterGraph R x) d S)=C (fun e=>x e.val) := by
    unfold C
    refine congrArg B (native_reference_ball_ignores_root_bits R S Z hZ _ _ ?_ d)
    intro e he
    simp only [ext,dite_eq_left he]
  have h₁ := eventProb_bit_split Z q hq h1 A C
  have h₂ := eventProb_bit_split Z q hq h1 (fun _=>True) C
  dsimp only at h₁ h₂
  change eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ C (fun e=>x e.val))=_ at h₁
  change eventProb P (fun x=>True ∧ C (fun e=>x e.val))=_ at h₂
  simp only [true_and,eventProb_true,one_mul,←hObs] at h₂
  rw [←h₂] at h₁
  simpa only [←hObs] using h₁

#print axioms native_reference_ball_event_pin_factor
end
end JSP960.CriticalQuery.FixedSample

