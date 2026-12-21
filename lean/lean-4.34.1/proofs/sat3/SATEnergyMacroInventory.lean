module

public import SATEnergyBridge
@[expose] public section

/-!
# Fit the ordinary signed inventory from repeated physical macros

A fixed rational word factory has a fixed bare inventory in each macro.
Separate its actual variable names into disjoint blocks, and fill excess
ordinary names by isolated vertices. Positive degree profile counts of
the repeated inventory dominate the original macro counts times the
number of blocks. No entropy or matching law is altered by this map.
-/
noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
open Finset Filter Response.ER Response.Regular Response.SATGraph

variable {J I P V : Type} [Fintype J] [Fintype I] [Fintype P] [Fintype V]

def macroLiterals (v : P → I × Bool) (names : J × I ↪ V) : J × P → V × Bool :=
  fun q => (names (q.1,(v q.2).1),(v q.2).2)

omit [Fintype J] [Fintype I] [Fintype P] [Fintype V] in
theorem macroLiterals_eq (v : P → I × Bool) (names : J × I ↪ V) (q : J × P)
    (j : J) (x : I) (b : Bool) :
    macroLiterals v names q = (names (j,x),b) ↔ q.1 = j ∧ v q.2 = (x,b) := by
  simp only [macroLiterals,names.injective.eq_iff,Prod.ext_iff]
  exact and_assoc

omit [Fintype I] [Fintype V] in
theorem macroLiterals_counts [DecidableEq I] [DecidableEq V] (v : P → I × Bool) (names : J × I ↪ V) (j : J)
    (x : I) (b : Bool) :
    histogram (macroLiterals v names) (names (j,x),b) = histogram v (x,b) := by
  unfold histogram
  let e : {s : J × P // macroLiterals v names s = (names (j,x),b)} ≃
      {p : P // v p = (x,b)} :=
    { toFun := fun q => ⟨q.val.2,((macroLiterals_eq v names q.val j x b).mp q.property).2⟩
      invFun := fun p => ⟨(j,p.val),(macroLiterals_eq v names (j,p.val) j x b).mpr ⟨rfl,p.property⟩⟩
      left_inv := fun q => Subtype.ext (Prod.ext
        ((macroLiterals_eq v names q.val j x b).mp q.property).1.symm rfl)
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

def macroPorts (k u : ℕ) : Fin k × Ports u ≃ Ports (k*u) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def macroNames {k p N : ℕ} (hn : k*p ≤ N) : Fin k × Fin p ↪ Fin N :=
  finProdFinEquiv.toEmbedding.trans ⟨fun x => x.castLE hn,fun _ _ h => Fin.ext (congrArg (fun z : Fin N => z.val) h)⟩

def repeatedInventory {k p N u : ℕ} (hn : k*p ≤ N) (v : Inventory p u) : Inventory N (k*u) :=
  fun s => macroLiterals v (macroNames hn) ((macroPorts k u).symm s)

omit [Fintype J] [Fintype I] [Fintype P] [Fintype V] in
theorem repeatedInventory_shape {k p N u : ℕ} (hn : k*p ≤ N) (v : Inventory p u)
    (j : Fin k) (x : Fin p) :
    shape (repeatedInventory hn v) (macroNames hn (j,x)) = shape v x := by
  funext b
  change histogram (repeatedInventory hn v) (macroNames hn (j,x),b) = histogram v (x,b)
  trans histogram (macroLiterals v (macroNames hn)) (macroNames hn (j,x),b)
  · unfold histogram
    apply Fintype.card_congr (Equiv.subtypeEquiv (macroPorts k u).symm ?_)
    intro s
    rfl
  · exact macroLiterals_counts v (macroNames hn) j x b

omit [Fintype J] [Fintype I] [Fintype P] [Fintype V] in
theorem repeatedInventory_count_le {k p N u : ℕ} (hn : k*p ≤ N) (v : Inventory p u)
    (a : Shape) :
    k * histogram (shape v) a ≤ histogram (shape (repeatedInventory hn v)) a := by
  unfold histogram
  let e : Fin k × {x : Fin p // shape v x = a} →
    {x : Fin N // shape (repeatedInventory hn v) x = a} :=
      fun q => ⟨macroNames hn (q.1,q.2.val),(repeatedInventory_shape hn v _ _).trans q.2.property⟩
  have he : Function.Injective e := by
    intro x y h
    have hm := (macroNames hn).injective (congrArg (fun z : {x : Fin N //
      shape (repeatedInventory hn v) x = a} => z.val) h)
    exact Prod.ext (congrArg (fun z : Fin k × Fin p => z.1) hm)
      (Subtype.ext (congrArg (fun z : Fin k × Fin p => z.2) hm))
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective e he

omit [Fintype J] [Fintype I] [Fintype P] [Fintype V] in
theorem repeatedInventory_short {k p N u : ℕ} (hn : k*p ≤ N) (v : Inventory p u)
    (α : ℝ) (a : Shape) :
    shortShape α (repeatedInventory hn v) a ≤
      max 0 (shapeLaw α a - (k:ℝ)*(histogram (shape v) a:ℝ)/N) := by
  unfold shortShape
  apply max_le_max le_rfl
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast repeatedInventory_count_le hn v a

omit [Fintype J] [Fintype I] [Fintype P] [Fintype V] in
theorem repeat_fits_population {α : ℝ} (hα : 0 < α) (p u t : ℕ)
    (h : (p:ℝ)*α ≤ u) :
    t^400*p ≤ Response.SATGraph.population α u t := by
  unfold Response.SATGraph.population
  apply Nat.le_succ_of_le
  apply Nat.le_floor
  rw [le_div_iff₀ hα]
  push_cast
  rw [mul_assoc]
  gcongr


/-- A concrete way to discharge the signed-profile clause of
`Boundary.Realization`. The density is the actual PaperFactory density,
and only the supplied finite macro inventory enters this calculation. -/
theorem paperFactory_profile_from_macro {α : ℝ} (hα : 0 < α) (F : PaperFactory α)
    {p : ℕ} (v : Inventory p F.u) (hfit : (p:ℝ)*α ≤ F.u)
    (hassign : ∀ t x, F.assign t x =
      repeatedInventory (repeat_fits_population hα p F.u t hfit) v)
    (a : Shape) {ε : ℝ} (hε : 0 < ε)
    (hprof : shapeLaw α a - ((histogram (shape v) a:ℝ) / F.u)*α < ε) :
    ∀ᶠ t in atTop, F.short t a ≤ ε := by
  let K := (histogram (shape v) a : ℝ) / F.u
  have hlim := ((F.density hα).const_mul K).const_sub (shapeLaw α a)
  filter_upwards [hlim.eventually (gt_mem_nhds hprof)] with t ht
  have hu : (F.u:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne F.u)
  have hN : (Response.SATGraph.population α F.u t : ℝ) ≠ 0 := by
    unfold Response.SATGraph.population
    positivity
  have heq : (↑(t^400 : ℕ) : ℝ) * (histogram (shape v) a:ℝ) /
      Response.SATGraph.population α F.u t = K*F.ratio t := by
    unfold K PaperFactory.ratio
    field_simp
    push_cast
    ring
  unfold PaperFactory.short
  refine (Probe.mono (F.tags t) (g := fun _ => ε) ?_).trans_eq (Probe.avg_const _ _)
  intro x
  rw [hassign]
  apply (repeatedInventory_short _ v α a).trans
  rw [heq]
  exact max_le hε.le (le_of_lt ht)

#print axioms paperFactory_profile_from_macro

#print axioms macroLiterals_counts
#print axioms repeatedInventory_shape
#print axioms repeatedInventory_count_le
#print axioms repeatedInventory_short
#print axioms repeat_fits_population
end Response.SATModel.EnergyBridge
