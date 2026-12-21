module

public import CriticalQueryOrderedCountDisintegration
@[expose] public section

/-! Deterministic count-list combinatorics: for a prescribed shape
with h short pieces, selecting one representative per piece costs
K^h, and every other prescribed role is confined to that piece's
bounded-radius neighborhood. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I C P : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype P] [DecidableEq P]

theorem finite_stencil_size_by_piece_balls
    (F : Finset (I→P)) (color : I→C) (rep : C→I)
    (ball : P→Finset P) (M : ℕ)
    (hb : ∀ x,(ball x).card≤M)
    (hShape : ∀ t∈F,∀ i,t i∈ball (t (rep (color i)))) :
    F.card≤(Fintype.card P)^Fintype.card C*M^Fintype.card I := by
  classical
  let representatives := fun t : I→P=>t∘rep
  have hF : F.card=∑ x : C→P,(F.filter (fun t=>representatives t=x)).card := by
    exact card_eq_sum_card_fiberwise (fun t _=>show representatives t∈univ from mem_univ _)
  have hCell (x : C→P) : (F.filter (fun t=>representatives t=x)).card≤M^Fintype.card I := by
    let G := F.filter (fun t=>representatives t=x)
    let H := ∀ i,↥(ball (x (color i)))
    let inj : ↥G→H := fun t i=>⟨t.val i,by
      obtain ⟨ht,hR⟩:=mem_filter.mp t.property
      have he : t.val (rep (color i))=x (color i) := congrFun hR (color i)
      simpa only [he] using hShape t.val ht i⟩
    have hInj : Function.Injective inj := by
      intro a b h
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun h i)
    have hC := Fintype.card_le_of_injective inj hInj
    change (F.filter (fun t=>representatives t=x)).card≤_
    rw [←Fintype.card_coe]
    change Fintype.card ↥G≤M^Fintype.card I
    apply hC.trans
    rw [Fintype.card_pi]
    have hAll : (∏ i:I,Fintype.card ↥(ball (x (color i)))) ≤ ∏ _i:I,M := by
      exact prod_le_prod' (fun i _=>by simpa only [Fintype.card_coe] using hb (x (color i)))
    simpa using hAll
  rw [hF]
  apply (sum_le_sum (fun x _=>hCell x)).trans_eq
  simp

#print axioms finite_stencil_size_by_piece_balls
end
end JSP960.CriticalQuery.Predictable

