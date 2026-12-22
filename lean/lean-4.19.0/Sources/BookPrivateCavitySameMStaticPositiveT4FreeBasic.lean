module

public import BookPrivateCavitySameMStaticPositiveT4TraceCarrier
public import BookPrivateCavitySameMStaticDualMomentEndpoint
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants Reservoir
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def t4FullCodegree (A : V→V→Bool) (x y : V) : ℕ :=
  ((univ : Finset V).filter (fun z=>A x z=true ∧ A y z=true)).card

def t4BookQuery (A : V→V→Bool) {r : ℕ} (f : (Bool ⊕ Fin r) ↪ V) : Bool :=
  decide (∀ b : Bool, ∀ i : Fin r,A (f (.inl b)) (f (.inr i))=true)

def t4BookTotal (A : V→V→Bool) (r : ℕ) : ℝ :=
  ∑ f : (Bool ⊕ Fin r) ↪ V,bit (t4BookQuery A f)

theorem t4_free_bonferroni_point (j : ℕ) :
    1-(j:ℝ)+(j.choose 2:ℝ)-(j.choose 3:ℝ)≤bit (decide (j=0)) := by
  cases j with
  | zero => norm_num [bit]
  | succ j =>
    simp only [Nat.succ_ne_zero,decide_false,bit,Bool.false_eq_true,ite_false]
    rw [Nat.cast_choose_two,Nat.cast_choose_eq_descPochhammer_div ℝ _ 3]
    norm_num [descPochhammer_succ_eval,Nat.cast_succ]
    have hh : (j:ℝ)*((j:ℝ)-1)*((j:ℝ)-2)≥0 := by
      rcases j with _|j
      · norm_num
      rcases j with _|j
      · norm_num
      have hJ : (2:ℝ)≤((j.succ.succ:ℕ):ℝ) := by exact_mod_cast (by omega : 2≤j.succ.succ)
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith only [hh]

theorem t4_free_ordered_pairs_eq (A : V→V→Bool) :
    (∑ x : V,∑ y ∈ (univ : Finset V).erase x, bit (decide (t4FullCodegree A x y=0))) =
      2*((freeFullSites A).card:ℝ) := by
  classical
  have hC (x y : V) : t4FullCodegree A x y=0 ↔ ¬∃ z,A x z=true ∧ A y z=true := by
    unfold t4FullCodegree
    rw [Finset.card_eq_zero,←Finset.not_nonempty_iff_eq_empty]
    simp only [Finset.Nonempty,mem_filter,mem_univ,true_and]
  let S := ((univ : Finset V) ×ˢ (univ : Finset V)).filter
    (fun z=>z.1≠z.2 ∧ t4FullCodegree A z.1 z.2=0)
  have hEq : (∑ x : V,∑ y ∈ (univ : Finset V).erase x,bit (decide (t4FullCodegree A x y=0))) = S.card := by
    unfold S
    simp only [Finset.card_filter,Nat.cast_sum,Finset.sum_product,bit,decide_eq_true_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl
    intro x _
    have hE (y : V) : (if x≠y ∧ t4FullCodegree A x y=0 then (1:ℝ) else 0)=
        if y∈(univ : Finset V).erase x then (if t4FullCodegree A x y=0 then 1 else 0) else 0 := by
      by_cases h : x=y
      · simp [h]
      · simp [h,Ne.symm h]
    simp only [hE,←Finset.sum_filter]
    congr 1
    ext y
    simp
  have hCard : S.card=2*(freeFullSites A).card := by
    let f := fun p : V×V=>Sym2.mk.uncurry p
    have hf : ∀ p∈S,f p∈freeFullSites A := by
      intro p hp
      have hh := (mem_filter.mp hp).2
      exact (freeFullSites_mk_iff A p.1 p.2).mpr ⟨hh.1,(hC _ _).mp hh.2⟩
    have hFib (q : Sym2 V) (hq : q∈freeFullSites A) :
        (S.filter fun p=>f p=q).card=2 := by
      let x := physicalU q
      let y := physicalV q
      have hxy : Sym2.mk x y=q := physicalEndpoints_spec q
      have hF := (freeFullSites_mk_iff A x y).mp (hxy ▸ hq)
      have hF' : (x,y)∈S := by
        simp [S,hF.1,(hC _ _).mpr hF.2]
      have hRev : (y,x)∈S := by
        have h := (hC y x).mpr (by simpa only [and_comm] using hF.2)
        simp [S,hF.1.symm,h]
      have hFin : (S.filter fun p=>f p=q)={(x,y),(y,x)} := by
        ext p
        simp only [mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨_,hp⟩
          have h : Sym2.mk.uncurry p=Sym2.mk.uncurry (x,y) := hp.trans hxy.symm
          rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
          · exact Or.inl (Prod.ext ha hb)
          · exact Or.inr (Prod.ext ha hb)
        · rintro (rfl|rfl)
          · exact ⟨hF',hxy⟩
          · exact ⟨hRev,Sym2.eq_swap.trans hxy⟩
      rw [hFin,card_pair]
      intro h
      exact hF.1 (congrArg Prod.fst h)
    have hS : ∑ q∈freeFullSites A,(S.filter fun p=>f p=q).card = S.card := by
      simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _ : V×V=>(1:ℕ)))
    rw [sum_congr rfl hFib,sum_const,nsmul_eq_mul] at hS
    linarith
  rw [hEq,hCard]
  norm_num
end
end JSP960.BookPrivateCavity.SameM
