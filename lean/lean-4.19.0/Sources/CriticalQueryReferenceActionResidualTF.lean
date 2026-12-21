module

public import CriticalQueryReferenceActionMarks
public import CriticalQueryReferenceVetoConditional
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conditional on the real fine tape AND all exact supplementary
readouts, the entire induced graph on the untouched set is still an
independent ER graph, in particular its TF event has exact product mass. -/
theorem reference_action_residual_TF (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool) (i : ℕ) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := referenceActionAugmentedTape R g i
    let U := fun y => R\(referenceActionState R g y i).found
    eventProb p (fun y => T y=T x∧erTriangleFree (U y) y)=
      eventProb p (fun y => T y=T x)*eventProb p (erTriangleFree (U x)) := by
  classical
  dsimp only
  let F := referenceFullFIFO R
  let n := referenceActionTime R g x i
  let p := bitField (E:=Finset V) q hp.le hq.le
  let D := (referenceActionState R g x i).found
  let U := R\D
  let E := U.powersetCard 2
  let P := (univ : Finset (Finset V))\E
  let L := referenceActionSupplement R g x i
  let T := referenceActionAugmentedTape R g i
  let Z := fun y => F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart ∧ ∀ e∈L,y e=x e
  let K (y : {e // e∉P}→Bool) (e : Finset V) : Bool := if h : e∉P then y ⟨e,h⟩ else false
  let B := fun y => erTriangleFree U (K y)
  have hU : ∀ e∈E,Disjoint (F.vertices e) (F.discovered (F.run x n refFIFOStart)) := by
    intro e he
    change Disjoint e D
    apply disjoint_left.mpr
    intro v hv hd
    exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 hv)).2 hd
  have hAll := reference_genuinely_unseen_inside_disjoint_trace F x refFIFOStart n E hU
  have hL : L⊆P := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hE
    have hSub := referenceActionSupplement_internal R g x i e he
    have heU := (mem_powersetCard.mp hE).1
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<e.card by rw [(mem_powersetCard.mp hE).2]; decide)
    exact (mem_sdiff.mp (heU hv)).2 (hSub hv)
  have hCond := reference_pinned_trace_unseen_product F x refFIFOStart n L P hL hAll q hp hq B
  have H : erTriangleFree U=(fun y : Finset V→Bool => B (fun e => y e.val)) := by
    funext y
    apply propext (erTriangleFree_congr_inside U y (K (fun e => y e.val)) ?_)
    intro e he
    have ht : e∉P := fun hp' => (mem_sdiff.mp hp').2 he
    simp [K,ht]
  have hZ : (fun y=>T y=T x)=Z := by
    funext y
    exact propext (referenceActionAugmentedTape_fiber R g i x y)
  have hPos : 0<eventProb p Z :=
    eventProb_of_positive_atom _ _ x ⟨rfl,fun _ _=>rfl⟩ (er_bit_atom_positive hp hq x)
  have hPast :
      (fun y => T y=T x∧erTriangleFree (R\(referenceActionState R g y i).found) y)=
        (fun y => Z y∧erTriangleFree U y) := by
    funext y
    by_cases hy : T y=T x
    · have hT : referenceActionTape R g i y=referenceActionTape R g i x := congrArg Prod.fst hy
      have hS := referenceActionState_known R g i y x hT
      have hz : Z y := (referenceActionAugmentedTape_fiber R g i x y).mp hy
      simp [hy,hz,hS,U,D]
    · have hz : ¬Z y := fun H' => hy ((referenceActionAugmentedTape_fiber R g i x y).mpr H')
      simp [hy,hz]
  have hBprob : eventProb p (erTriangleFree U)=eventProb (bitField (E:={e // e∉P}) q hp.le hq.le) B := by
    rw [H]
    have HH := eventProb_bit_split P q hp.le hq.le (fun _ => True) B
    dsimp only at HH
    rw [eventProb_true,one_mul] at HH
    have hPred : (fun w : Finset V→Bool => True ∧ B ((split (fun e => e∈P) w).2))=
        (fun y : Finset V→Bool => B (fun e => y e.val)) := by
      funext w
      exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
    rwa [hPred] at HH
  change eventProb p (fun y => T y=T x∧erTriangleFree (R\(referenceActionState R g y i).found) y)=_
  rw [hPast,hZ,hBprob,H]
  dsimp only at hCond
  exact ((div_eq_iff hPos.ne').mp hCond).trans (mul_comm _ _)

end
end JSP960.CriticalQuery.Reference
