module

public import CriticalQueryReferenceReadTrace
public import CriticalQueryReferenceERLaw
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section

variable {V E State : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Given a positive-probability fine trace, an arbitrary subcollection
of unseen edges has the original joint Bernoulli law. In particular,
the prior law on untouched coordinates is not conditional on future
counts or on unreported checks of those coordinates. -/
theorem reference_trace_remainder_conditional
    (F : AnchoredExposure V E State) (x : E→Bool)
    (s : State) (n : ℕ) (R : Finset E)
    (hAll : ∀ e b,(e,b)∈F.readTrace x n s→e∈R)
    (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (B : ({e // e∉R}→Bool)→Prop)
    (hpos : 0<eventProb (bitField (E:=E) q hp hq) (fun y => F.readTrace y n s=F.readTrace x n s)) :
    let p := bitField (E:=E) q hp hq
    eventProb p (fun y => F.readTrace y n s=F.readTrace x n s∧B (fun e => y e.val)) /
      eventProb p (fun y => F.readTrace y n s=F.readTrace x n s) =
      eventProb (bitField (E:={e // e∉R}) q hp hq) B := by
  let p := bitField (E:=E) q hp hq
  let p₀ := bitField (E:=↥R) q hp hq
  let p₁ := bitField (E:={e // e∉R}) q hp hq
  let P := split (fun e => e∈R)
  let A (y : R→Bool) := ∀ e b (he : (e,b)∈F.readTrace x n s), y ⟨e,hAll e b he⟩=b
  have hE : (fun y : E→Bool => F.readTrace y n s=F.readTrace x n s)=
    (fun y => A (P y).1) := by
    funext y
    exact propext (F.trace_fiber_iff x y n s)
  have hD : eventProb p (fun y => F.readTrace y n s=F.readTrace x n s)=eventProb p₀ A := by
    rw [hE]
    exact eventProb_bit_restrict R q hp hq A
  have hD' : 0<eventProb p₀ A := by rwa [hD] at hpos
  change _=eventProb p₁ B
  have hJoint : (fun y : E→Bool => F.readTrace y n s=F.readTrace x n s∧B (fun e => y e.val))=
      (fun y => A (P y).1∧B (P y).2) := by
    funext y
    rw [show (F.readTrace y n s=F.readTrace x n s)=A (P y).1 from congrFun hE y]
    rfl
  rw [hJoint,hE]
  rw [eventProb_bit_split R q hp hq A B,←hE,hD]
  exact mul_div_cancel_left₀ _ hD'.ne'

/-- If we take the complement of a residual edge mask whose two endpoints
are unseen, the only premise of the product theorem is automatic. -/
theorem reference_genuinely_unseen_inside_disjoint_trace
    (F : AnchoredExposure V E State) (x : E→Bool)
    (s : State) (n : ℕ) (U : Finset E)
    (hU : ∀ e∈U,Disjoint (F.vertices e) (F.discovered (F.run x n s))) :
    ∀ e b,(e,b)∈F.readTrace x n s→e∈(univ : Finset E)\U := by
  intro e b h
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  exact fun he => F.trace_reads_attached x n s e b h (hU e he)

end
end JSP960.CriticalQuery.Reference
