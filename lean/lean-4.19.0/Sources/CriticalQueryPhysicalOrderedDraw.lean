module

public import CriticalQueryLiftedCountDisintegration
public import CriticalQueryOrderedChildRanks
@[expose] public section

/-! A uniformly ordered fresh batch is explicitly sampled by painting
one child at a time, without replacement. Its image is exactly the
physical hypergeometric child set conditional on the discovered count.
This removes the deterministic-order issue of the older scheduler. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def emptyOrderedDraw : (m : ℕ)→Path (Option V) m
  | 0 => PUnit.unit
  | m+1 => (none,emptyOrderedDraw m)

def drawnOrderFinset : (m : ℕ)→Path (Option V) m→Finset V
  | 0,_ => ∅
  | m+1,w => w.1.elim (drawnOrderFinset m w.2) (fun x=>insert x (drawnOrderFinset m w.2))

def drawnOrderList : (m : ℕ)→Path (Option V) m→List V
  | 0,_ => []
  | m+1,w => w.1.elim (drawnOrderList m w.2) (fun x=>x::drawnOrderList m w.2)

def trueUniformOrderedDraw : (m : ℕ)→(U : Finset V)→m≤U.card→FiniteLaw (Path (Option V) m)
  | 0,_,_ => nilLaw
  | m+1,U,h =>
    let Q := mapLaw (uniformRootLaw U (card_pos.mp (Nat.zero_lt_succ m |>.trans_le h))) some
    join Q (fun
      | none => dummy (emptyOrderedDraw m)
      | some x => if hx : x∈U then
          trueUniformOrderedDraw m (U.erase x) (by
            have e := card_erase_add_one hx
            omega)
        else dummy (emptyOrderedDraw m))

omit [Fintype V] in
theorem drawnOrderFinset_eq_list (m : ℕ) (w : Path (Option V) m) :
    drawnOrderFinset m w=(drawnOrderList m w).toFinset := by
  induction m with
  | zero => simp [drawnOrderFinset,drawnOrderList]
  | succ m ih =>
    obtain ⟨a,ws⟩:=w
    cases a <;> simp [drawnOrderFinset,drawnOrderList,ih ws]

theorem uniformRootLaw_some_support (U : Finset V) (hU : U.Nonempty) (a : Option V) :
    (mapLaw (uniformRootLaw U hU) some).mass a=
      a.elim 0 (fun x=>if x∈U then 1/(U.card:ℝ) else 0) := by
  cases a <;> simp [mapLaw,pushMass,uniformRootLaw]

theorem true_uniform_ordered_draw_mean (m : ℕ) (U : Finset V) (h : m≤U.card)
    (f : Finset V→ℝ) :
    pathMean (trueUniformOrderedDraw m U h) (fun w=>f (drawnOrderFinset m w))=
      pathMean (retainedSliceLaw U m h) f := by
  induction m generalizing U f with
  | zero =>
    rw [pathMean_sliceLaw]
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>f ∅)=sliceMean U 0 f
    simp [pathMean,nilLaw,sliceMean]
  | succ m ih =>
    let Q := mapLaw (uniformRootLaw U (card_pos.mp (Nat.zero_lt_succ m |>.trans_le h))) some
    rw [trueUniformOrderedDraw,pathMean_join_exact,pathMean_sliceLaw,Fintype.sum_option]
    have h0 : Q.mass none=0 := uniformRootLaw_some_support U _ none
    change Q.mass none*_+(∑ x : V,Q.mass (some x)*_)=_
    rw [h0,zero_mul,zero_add]
    have hRow (x : V) : Q.mass (some x)*pathMean
        (if hx : x∈U then trueUniformOrderedDraw m (U.erase x) (by
          have e := card_erase_add_one hx
          omega) else dummy (emptyOrderedDraw m))
        (fun w=>f (insert x (drawnOrderFinset m w))) =
      if x∈U then sliceMean U (m+1) (fun S=>if x∈S then 1/(S.card:ℝ)*f (insert x (S.erase x)) else 0) else 0 := by
      rw [uniformRootLaw_some_support]
      change (if x∈U then 1/(U.card:ℝ) else 0)*_ = _
      by_cases hx : x∈U
      · have hk : m≤(U.erase x).card := by have e := card_erase_add_one hx; omega
        rw [dif_pos hx,if_pos hx,if_pos hx,ih (U.erase x) hk (fun C=>f (insert x C)),pathMean_sliceLaw]
        exact (sliceMean_restart U x m hx hk (fun C=>f (insert x C))).symm
      · simp [hx]
    simp only [drawnOrderFinset,Option.elim_some,hRow,←sum_filter,filter_mem_eq_inter,univ_inter,←sliceMean_sum]
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro S hS
    have hSU := (mem_powersetCard.mp hS).1
    simp only [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSU]
    have hE : (∑ x∈S,1/(S.card:ℝ)*f (insert x (S.erase x)))=
        ∑ _∈S,1/(S.card:ℝ)*f S := by
      exact sum_congr rfl (fun x hx=>by rw [insert_erase hx])
    rw [hE,sum_const,nsmul_eq_mul]
    have hS0 : (S.card:ℝ)≠0 := by
      exact_mod_cast (show S.card≠0 from (mem_powersetCard.mp hS).2.symm ▸ (Nat.succ_ne_zero m))
    field_simp

theorem true_uniform_ordered_draw_push (m : ℕ) (U : Finset V) (h : m≤U.card) :
    mapLaw (trueUniformOrderedDraw m U h) (drawnOrderFinset m)=retainedSliceLaw U m h := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  exact true_uniform_ordered_draw_mean m U h f

#print axioms true_uniform_ordered_draw_push
end
end JSP960.CriticalQuery.FixedSample

