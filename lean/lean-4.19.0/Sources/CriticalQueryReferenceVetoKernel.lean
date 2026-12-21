module

public import CriticalQueryReferenceVetoConditional
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section

variable {V State : Type*} [Fintype V] [DecidableEq V]

noncomputable def inflateRemainder (P : Finset (Finset V))
    (y : {e // e∉P}→Bool) (e : Finset V) : Bool := if h : e∉P then y ⟨e,h⟩ else false

theorem er_veto_kernel_on_untouched_edges
    (F : AnchoredExposure V (Finset V) State) (hF : ∀ e,F.vertices e=e)
    (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (x : Finset V→Bool) (n : ℕ) (s : State)
    (hpos : 0<eventProb (bitField (E:=Finset V) q hp hq)
      (fun y => F.readTrace y n s=F.readTrace x n s)) :
    let U := R\F.discovered (F.run x n s)
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp hq
    let p₁ := bitField (E:={e // e∉P}) q hp hq
    let Z (y : Finset V→Bool) := F.readTrace y n s=F.readTrace x n s
    0<eventProb p₁ A →
    ∀ B : ({e // e∉P}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree (R\F.discovered (F.run y n s)) y∧B (fun e => y e.val))) /
        eventProb p (fun y => Z y∧erTriangleFree (R\F.discovered (F.run y n s)) y) =
      eventProb p₁ (fun y => A y∧B y)/eventProb p₁ A := by
  classical
  dsimp only
  intro hA B
  let U := R\F.discovered (F.run x n s)
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
  let p := bitField (E:=Finset V) q hp hq
  let p₁ := bitField (E:={e // e∉P}) q hp hq
  let Z (y : Finset V→Bool) := F.readTrace y n s=F.readTrace x n s
  let W (y : Finset V→Bool) := erTriangleFree (R\F.discovered (F.run y n s)) y
  let ρ (y : Finset V→Bool) (e : {e // e∉P}) := y e.val
  change eventProb p (fun y => Z y∧(W y∧B (ρ y))) / eventProb p (fun y => Z y∧W y)=
    eventProb p₁ (fun y => A y∧B y)/eventProb p₁ A
  have hU : ∀ e∈U.powersetCard 2,Disjoint (F.vertices e) (F.discovered (F.run x n s)) := by
    intro e he
    rw [hF]
    exact disjoint_left.mpr (fun v hv hd => (mem_sdiff.mp ((mem_powersetCard.mp he).1 hv)).2 hd)
  have hAll := reference_genuinely_unseen_inside_disjoint_trace F x s n (U.powersetCard 2) hU
  have H (y : Finset V→Bool) (hy : Z y) : W y↔A (ρ y) := by
    have hRun := (F.trace_congr x y n s ((F.trace_fiber_iff x y n s).mp hy)).2
    change erTriangleFree (R\F.discovered (F.run y n s)) y ↔ _
    rw [hRun]
    apply erTriangleFree_congr_inside
    intro e he
    have hEx : e∉P := fun he' => (mem_sdiff.mp he').2 he
    simp [A,ρ,inflateRemainder,hEx]
  have hN : (fun y => Z y∧(W y∧B (ρ y)))=(fun y => Z y∧(A (ρ y)∧B (ρ y))) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨h.1,(H y h.1).mp h.2.1,h.2.2⟩,
      fun h => ⟨h.1,(H y h.1).mpr h.2.1,h.2.2⟩⟩
  have hD : (fun y => Z y∧W y)=(fun y => Z y∧A (ρ y)) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨h.1,(H y h.1).mp h.2⟩,fun h => ⟨h.1,(H y h.1).mpr h.2⟩⟩
  have hN' := (div_eq_iff hpos.ne').mp
    (reference_trace_remainder_conditional F x s n P hAll q hp hq (fun z => A z∧B z) hpos)
  have hD' := (div_eq_iff hpos.ne').mp
    (reference_trace_remainder_conditional F x s n P hAll q hp hq A hpos)
  change eventProb p (fun y => Z y∧(A (ρ y)∧B (ρ y)))=
    eventProb p₁ (fun y => A y∧B y)*eventProb p Z at hN'
  change eventProb p (fun y => Z y∧A (ρ y))=eventProb p₁ A*eventProb p Z at hD'
  rw [hN,hD,hN',hD']
  exact mul_div_mul_right _ _ hpos.ne'

end
end JSP960.CriticalQuery.Reference
