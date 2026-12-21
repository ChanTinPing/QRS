module

public import CriticalQueryReferenceTraceRemainder
public import CriticalQueryReferenceERTriangleVeto
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section

variable {V State : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem erTriangleFree_congr_inside (R : Finset V) (x y : Finset V→Bool)
    (h : ∀ e∈R.powersetCard 2,x e=y e) :
    erTriangleFree R x ↔ erTriangleFree R y := by
  have H (t : Finset V) (ht : t∈triangleRoster R) : allPresent (triangleMask t) x ↔
      allPresent (triangleMask t) y := by
    have he : triangleMask t⊆R.powersetCard 2 := by
      intro e he
      exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans (mem_powersetCard.mp ht).1,
        (mem_powersetCard.mp he).2⟩
    exact ⟨fun H e he' => (h e (he he')).symm.trans (H e he'),
      fun H e he' => (h e (he he')).trans (H e he')⟩
  exact ⟨fun Hx t ht Hyt => Hx t ht ((H t ht).mpr Hyt),
    fun Hy t ht Hxt => Hy t ht ((H t ht).mp Hxt)⟩

theorem er_veto_exact_after_fixed_trace
    (F : AnchoredExposure V (Finset V) State) (hF : ∀ e,F.vertices e=e)
    (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (x : Finset V→Bool) (n : ℕ) (s : State)
    (hpos : 0<eventProb (bitField (E:=Finset V) q hp hq)
      (fun y => F.readTrace y n s=F.readTrace x n s)) :
    let p := bitField (E:=Finset V) q hp hq
    let U := R\F.discovered (F.run x n s)
    eventProb p (fun y => F.readTrace y n s=F.readTrace x n s∧
      erTriangleFree (R\F.discovered (F.run y n s)) y) =
      eventProb p (fun y => F.readTrace y n s=F.readTrace x n s)*
        eventProb p (erTriangleFree U) := by
  classical
  let p := bitField (E:=Finset V) q hp hq
  let U := R\F.discovered (F.run x n s)
  let E := U.powersetCard 2
  let P := (univ : Finset (Finset V))\E
  let Z := fun y => F.readTrace y n s=F.readTrace x n s
  let K (y : {e // e∉P}→Bool) (e : Finset V) : Bool := if h : e∉P then y ⟨e,h⟩ else false
  let B := fun y => erTriangleFree U (K y)
  have hU : ∀ e∈E,Disjoint (F.vertices e) (F.discovered (F.run x n s)) := by
    intro e he
    rw [hF]
    apply disjoint_left.mpr
    intro v hv hd
    exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 hv)).2 hd
  have hAll := reference_genuinely_unseen_inside_disjoint_trace F x s n E hU
  have hCond := reference_trace_remainder_conditional F x s n P hAll q hp hq B hpos
  have H : erTriangleFree U=(fun y : Finset V→Bool => B (fun e => y e.val)) := by
    funext y
    apply propext (erTriangleFree_congr_inside U y (K (fun e => y e.val)) ?_)
    intro e he
    have ht : e∉P := fun hp' => (mem_sdiff.mp hp').2 he
    simp [K,ht]
  have hPast :
      (fun y => Z y∧erTriangleFree (R\F.discovered (F.run y n s)) y)=
        (fun y => Z y∧erTriangleFree U y) := by
    funext y
    by_cases hy : Z y
    · have hS := (F.trace_congr x y n s ((F.trace_fiber_iff x y n s).mp hy)).2
      simp [U,hS]
    · simp [hy]
  have hBprob : eventProb p (erTriangleFree U)=eventProb (bitField (E:={e // e∉P}) q hp hq) B := by
    rw [H]
    have HH := eventProb_bit_split P q hp hq (fun _ => True) B
    dsimp only at HH
    rw [eventProb_true,one_mul] at HH
    have hPred : (fun w : Finset V→Bool => True ∧ B ((split (fun e => e∈P) w).2))=
        (fun y : Finset V→Bool => B (fun e => y e.val)) := by
      funext w
      exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
    rwa [hPred] at HH
  change eventProb p (fun y => Z y∧erTriangleFree (R\F.discovered (F.run y n s)) y)=_
  rw [hPast,hBprob,H]
  dsimp only at hCond
  have HH := (div_eq_iff hpos.ne').mp hCond
  simpa only [Z,mul_comm] using HH

end
end JSP960.CriticalQuery.Reference
