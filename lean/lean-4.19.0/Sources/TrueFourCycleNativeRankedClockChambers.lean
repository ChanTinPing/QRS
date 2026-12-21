module

public import TrueFourCycleNativeOwnPivotRowInvariant
@[expose] public section

/-! The chronological chamber for the paid marks is chosen from
an exponentially sized family, not m! chambers. A color records
which active branch orders a mark. Within each color the known
rank (or private address depth) makes the order unique. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {A C : Type*}

theorem ranked_color_orders_are_equal {s t : List A} (color : A→C) (rk : A→ℕ)
    (perm : s.Perm t) (same : s.map color=t.map color)
    (hs : s.Pairwise (fun a b=>color a=color b → rk a<rk b))
    (ht : t.Pairwise (fun a b=>color a=color b → rk a<rk b)) :
    s=t := by
  induction s generalizing t with
  | nil => exact perm.nil_eq
  | cons a s ih =>
    cases t with
    | nil => simp at perm
    | cons b t =>
      have hc : color a=color b := (List.cons.inj same).1
      have ha : a∈b::t := perm.mem_iff.mp List.mem_cons_self
      have hb : b∈a::s := perm.mem_iff.mpr List.mem_cons_self
      have hA : a=b := by
        rcases List.mem_cons.mp ha with he|ha
        · exact he
        rcases List.mem_cons.mp hb with he|hb
        · exact he.symm
        have ha' := (List.pairwise_cons.mp hs).1 _ hb hc
        have hb' := (List.pairwise_cons.mp ht).1 _ ha hc.symm
        exact (lt_asymm ha' hb').elim
      subst b
      exact congrArg (List.cons a) (ih (List.Perm.cons_inv perm) (List.cons.inj same).2
        (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2)

def RankCompatibleRouteOrders {m : ℕ} (color : A→C) (rk : A→ℕ) :=
  {σ : Fin m≃A // (List.ofFn (fun j=>σ j)).Pairwise
    (fun a b=>color a=color b → rk a<rk b)}

theorem rank_compatible_route_orders_card [Fintype A] [Fintype C]
    {m : ℕ} (color : A→C) (rk : A→ℕ) :
    Nat.card (RankCompatibleRouteOrders (m:=m) color rk)≤(Fintype.card C)^m := by
  classical
  letI : Fintype (RankCompatibleRouteOrders (m:=m) color rk) := Subtype.fintype _
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Fin m→C) := ?_
    _ = _ := by simp [Fintype.card_fun]
  apply Fintype.card_le_of_injective (fun z : RankCompatibleRouteOrders (m:=m) color rk=>fun j=>color (z.val j))
  intro x y hh
  let l := List.ofFn (fun j=>x.val j)
  let r := List.ofFn (fun j=>y.val j)
  have hnodup (σ : Fin m≃A) : (List.ofFn (fun j=>σ j)).Nodup := List.nodup_ofFn_ofInjective σ.injective
  have hMem (σ : Fin m≃A) (a : A) : a∈List.ofFn (fun j=>σ j) :=
    List.mem_ofFn.mpr ⟨σ.symm a,σ.apply_symm_apply a⟩
  have hP : l.Perm r := by
    apply List.perm_of_nodup_nodup_toFinset_eq (hnodup x.val) (hnodup y.val)
    ext a
    simp only [List.mem_toFinset]
    exact iff_of_true (hMem x.val a) (hMem y.val a)
  have hM : l.map color=r.map color := by
    simp only [l,r,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn hh
  have hL : l=r := ranked_color_orders_are_equal color rk hP hM x.property y.property
  apply Subtype.ext
  ext j
  have hv := congrArg (fun G : List A=>G[j.val]?) hL
  simpa [l,r] using hv

theorem strictly_sorted_paid_clocks_fit_rank_chamber
    [Fintype A] {m : ℕ} (hm : Fintype.card A=m) (color : A→C) (rk : A→ℕ)
    (clock : A→ℝ) (hNoTie : Function.Injective clock)
    (hWithin : ∀ a b,color a=color b → clock a<clock b → rk a<rk b) :
    ∃ σ : RankCompatibleRouteOrders (m:=m) color rk, StrictMono (clock∘σ.val) := by
  classical
  letI : LinearOrder A := LinearOrder.lift' clock hNoTie
  let σ := Fintype.orderIsoFinOfCardEq A hm
  have hMo : StrictMono (clock∘σ.toEquiv) := σ.strictMono
  refine ⟨⟨σ.toEquiv,?_⟩,hMo⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hIJ hg
  have hh : (⟨i,by simpa using hi⟩ : Fin m)<⟨j,by simpa using hj⟩ := hIJ
  simpa [σ] using hWithin (σ ⟨i,by simpa using hi⟩) (σ ⟨j,by simpa using hj⟩)
    (by simpa using hg) (hMo hh)

end
end JSP960.TrueFourCycle

