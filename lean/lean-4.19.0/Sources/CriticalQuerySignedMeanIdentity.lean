module

public import CriticalQueryActualOldTail
public import CriticalQueryClippedQueueRates
@[expose] public section

/-!
# Signed rate identity: residual population cancels the deterministic overlap
At the order-one offspring coordinate, the true denominator need not be
replaced by n prematurely. The signed depletion c·i, with c=D²/n, cancels
its own linear exposure D·i exactly. The tracked residual is the difference
between the true exposed amount and that baseline.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section

theorem fixed_size_offspring_center_identity
    (n D seen i left degree code old root : ℝ) (hn : n≠0) (hleft : n-seen≠0) :
    let q := left/(n-seen)
    q*(degree-code+old-root)-left*D/n =
    q*(degree-D)-q*(code-(D^2/n)*i)+q*old-q*root+
       (left*D/n)*((seen-D*i)/(n-seen)) := by
  dsimp only
  field_simp [hn,hleft]
  ring

theorem inequality_five_square (a b c d e : ℝ) :
    (a+b+c+d+e)^2≤5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def ordinaryRawCode (x0 : V) (i : ℕ) : ℕ :=
  ∑ y∈(C.state i).processed,(hostHits G y (hostHits G (C.parent x0 i) P)).card

def newlyForcedLoss (x0 : V) (i : ℕ) : ℕ :=
  ((hostHits G (C.parent x0 i) P∩(C.state i).roots) \
    neighborUnion G P (C.state i).processed).card

omit [Fintype V] in
theorem ordinary_new_neighbors_exact (x0 : V) (i : ℕ) (hi : i∈C.popIndices) :
    ((hostHits G (C.parent x0 i) (C.state i).unseen).card:ℝ) =
      ((hostHits G (C.parent x0 i) P).card:ℝ)-(ordinaryRawCode C x0 i:ℝ)+
        (C.oldCount x0 i:ℝ)-(newlyForcedLoss C x0 i:ℝ) := by
  let x := C.parent x0 i
  let D := (C.state i).processed
  let R := (C.state i).roots
  let B := hostHits G x P
  have hiK : i<K := mem_range.mp (mem_filter.mp hi).1
  have he := exact_fresh_depletion G P D R x
  have hU := C.population i hiK.le
  have hU' : (C.state i).unseen=actualUnseen G P D R := hU
  rw [←hU'] at he
  have hFilter : B∩neighborUnion G P D =
      B.filter (fun z=>1≤hitsNat G D z) := by
    ext z
    simp only [mem_inter,mem_filter]
    constructor
    · rintro ⟨hx,hv⟩
      obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hv
      exact ⟨hx,one_le_card.mpr ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp hw).2.symm⟩⟩⟩
    · rintro ⟨hx,hN⟩
      obtain ⟨y,hy⟩ := one_le_card.mp hN
      exact ⟨hx,mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,
        mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).2.symm⟩⟩⟩
  have he' : (hostHits G x (C.state i).unseen).card+ordinaryRawCode C x0 i+newlyForcedLoss C x0 i =
       B.card+C.oldCount x0 i := by
    change (hostHits G x (C.state i).unseen).card +
      (∑ y∈D,(hostHits G y B).card)+((B∩R) \ neighborUnion G P D).card =
      B.card+((∑ y∈D,(hostHits G y B).card)-(B∩neighborUnion G P D).card) at he
    rw [← twoStep_incidence G B D,hFilter] at he
    change (hostHits G x (C.state i).unseen).card+
      (∑ y∈D,(hostHits G y B).card)+newlyForcedLoss C x0 i =
       B.card+C.oldCount x0 i
    rw [← twoStep_incidence G B D]
    exact he
  have hc := congrArg (fun a : ℕ=>(a:ℝ)) he'
  push_cast at hc
  change ((hostHits G x (C.state i).unseen).card:ℝ) =
    (B.card:ℝ)-(ordinaryRawCode C x0 i:ℝ)+(C.oldCount x0 i:ℝ)-(newlyForcedLoss C x0 i:ℝ)
  linarith

omit [Fintype V] in
theorem ordinary_forced_loss_cap (hS : S⊆P) (x0 : V) (i : ℕ) (hi : i∈C.popIndices) :
    newlyForcedLoss C x0 i ≤ (hostHits G (C.parent x0 i) S).card := by
  apply le_trans _ (C.actual_forced_root_count_le_sample hS i (mem_range.mp (mem_filter.mp hi).1).le _)
  apply card_le_card
  intro w hw
  obtain ⟨⟨h1,h2⟩,_⟩ := mem_sdiff.mp hw |>.imp mem_inter.mp id
  exact mem_filter.mpr ⟨h2,(mem_filter.mp h1).2⟩

#print axioms fixed_size_offspring_center_identity
#print axioms ordinary_new_neighbors_exact
end
end JSP960.CriticalQuery.FixedSample
