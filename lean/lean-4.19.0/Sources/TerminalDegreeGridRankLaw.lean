module

public import TerminalDegreeFinitePriorityReplay
public import TerminalDegreeAdaptiveUniformGate
public import CriticalQueryOrderedChildRanks
public import PriorityClockLaw
@[expose] public section

/-!
# Atomless priorities can be replaced by a fine finite priority grid

On its injectivity event the grid has exactly uniform complete ranks, not
just asymptotically exchangeable ranks. No actual exploration transcript
is conditioned on that injectivity event. Its exceptional probability is
paid once globally. The same comparison applies to each private
occurrence tree, with that tree's finite coordinate set size.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def gridLaw (m : ℕ) : FiniteLaw (E→Fin (m+1)) :=
  piLaw (fun _=>uniformFinite (Fin (m+1)))

theorem grid_probability_pair_tie (m : ℕ) {i j : E} (hij : i≠j) :
    probability (gridLaw (E:=E) m) (fun x=>x i=x j)=1/(m+1:ℝ) := by
  classical
  let B := gridLaw (E:=E) m
  let q : ℝ := 1/(m+1:ℝ)
  have hb (z : Fin (m+1)) :
      probability B (fun x=>x i=z ∧ x j=z)=q*q := by
    have he : (fun x : E→Fin (m+1)=>x i=z ∧ x j=z)=
        (fun x=>∀ e∈({i,j}:Finset E), x e=(fun _=>z) e) := by
      ext x
      simp
    rw [he,show B=piLaw (fun _ : E=>uniformFinite (Fin (m+1))) from rfl,finite_priority_cylinder_mass]
    rw [prod_pair hij]
    simp [uniformFinite,q]
  have hEq : probability B (fun x=>x i=x j)=∑ z : Fin (m+1),probability B (fun x=>x i=z ∧ x j=z) := by
    unfold probability
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases heq : x i=x j
    · rw [ite_eq_left heq]
      rw [sum_eq_single (x i)]
      · rw [ite_eq_left ⟨rfl,heq.symm⟩]
      · intro z _ hz
        rw [ite_eq_right (fun h=>hz h.1.symm)]
      · simp
    · rw [ite_eq_right heq]
      symm
      exact sum_eq_zero (fun z _=>ite_eq_right (fun hz=>heq (hz.1.trans hz.2.symm)))
  change probability B _ = q
  rw [hEq]
  simp_rw [hb]
  simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,q]
  field_simp

theorem grid_probability_any_tie (m : ℕ) :
    probability (gridLaw (E:=E) m) (fun x=>¬Function.Injective x)≤
      (Fintype.card E:ℝ)^2/(m+1:ℝ) := by
  classical
  let B := gridLaw (E:=E) m
  let S := fun (p : E×E) (x : E→Fin (m+1)) => p.1≠p.2 ∧ x p.1=x p.2
  have hEq : (fun x : E→Fin (m+1)=>¬Function.Injective x) =
      (fun x=>∃ p : E×E, S p x) := by
    ext x
    simp only [Function.Injective, ne_eq,S, Prod.exists]
    push Not
    constructor <;> rintro ⟨a,b,h₁,h₂⟩ <;> exact ⟨a,b,h₂,h₁⟩
  rw [hEq]
  calc
    _ ≤ ∑ p : E×E, probability B (S p) := degree_probability_exist_le B S
    _ ≤ ∑ _p : E×E, 1/(m+1:ℝ) := by
      apply sum_le_sum
      intro p _
      by_cases h : p.1=p.2
      · simp [S,h,probability_const]
        positivity
      · have h' : (S p)=(fun x=>x p.1=x p.2) := by ext x; simp [S,h]
        rw [h',grid_probability_pair_tie m h]
    _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,div_eq_mul_inv,pow_two]

abbrev GridRank (E : Type*) [Fintype E] := Fin (Fintype.card E)≃E

instance : Nonempty (GridRank E) := ⟨(Fintype.equivFin E).symm⟩

def gridChamber {m : ℕ} (e : GridRank E) (x : E→Fin (m+1)) : Prop :=
  StrictMono (x∘e)

omit [DecidableEq E] in
theorem grid_chamber_iff_exists {m : ℕ} (x : E→Fin (m+1)) :
    (∃ e : GridRank E,gridChamber e x)↔Function.Injective x := by
  constructor
  · rintro ⟨e,he⟩
    intro i j h
    apply e.symm.injective
    exact he.injective (by simpa using h)
  · intro hx
    let : LinearOrder E := LinearOrder.lift' x hx
    let e := Fintype.orderIsoFinOfCardEq E rfl
    exact ⟨e.toEquiv,e.strictMono⟩

omit [DecidableEq E] in
theorem grid_chamber_unique {m : ℕ} {e f : GridRank E} {x : E→Fin (m+1)}
    (he : gridChamber e x) (hf : gridChamber f x) : e=f := by
  let g : Equiv.Perm (Fin (Fintype.card E)) := e.trans f.symm
  have hg : StrictMono g := by
    intro i j hij
    apply hf.lt_iff_lt.mp
    simpa [g] using he hij
  ext i
  have hu : g i ≤ i := hg.dual.le_apply (x:=OrderDual.toDual i)
  have hi : g i=i := le_antisymm hu (hg.le_apply (x:=i))
  simpa [g] using congrArg f hi

theorem grid_chamber_equal (m : ℕ) (e f : GridRank E) :
    probability (gridLaw m) (gridChamber e)=probability (gridLaw m) (gridChamber f) := by
  classical
  let p : Equiv.Perm E := e.symm.trans f
  let sh : Equiv.Perm (E→Fin (m+1)) :=
    { toFun := fun x=>x∘p
      invFun := fun x=>x∘p.symm
      left_inv:=by intro x; funext a; simp
      right_inv:=by intro x; funext a; simp }
  have hc (x : E→Fin (m+1)) :
      gridChamber e (sh x) ↔ gridChamber f x := by
    simp [gridChamber,sh,p,Function.comp_def]
  have hm (x : E→Fin (m+1)) : (gridLaw m).mass (sh x)=(gridLaw m).mass x := by
    change (∏ i : E, (uniformFinite (Fin (m+1))).mass ((sh x) i))=
      ∏ i : E, (uniformFinite (Fin (m+1))).mass (x i)
    simp only [uniformFinite]
  unfold probability
  rw [←Equiv.sum_comp sh (fun x=>if gridChamber e x then (gridLaw m).mass x else 0)]
  simp_rw [hc,hm]

/-- Summing disjoint rank chambers does not pay their possibly huge
number; the conditional reference is exactly uniform on all ranks. -/
theorem grid_rank_fibre_uniform_scaled (m : ℕ) (B : GridRank E→Prop) :
    probability (gridLaw m) (fun x=>∃ e,gridChamber e x ∧ B e)=
      probability (gridLaw (E:=E) m) Function.Injective *
      probability (uniformFinite (GridRank E)) B := by
  classical
  let e₀ : GridRank E := (Fintype.equivFin E).symm
  let p := gridLaw (E:=E) m
  let c := probability p (gridChamber e₀)
  have hs (S : GridRank E→Prop) :
      probability p (fun x=>∃ e,gridChamber e x ∧ S e)=
        ∑ e : GridRank E, if S e then c else 0 := by
    have hOne : probability p (fun x=>∃ e,gridChamber e x ∧ S e)=
        ∑ e : GridRank E, probability p (fun x=>gridChamber e x ∧ S e) := by
      unfold probability
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      by_cases h : ∃ e,gridChamber e x ∧ S e
      · rw [ite_eq_left h]
        obtain ⟨e,he⟩ := h
        rw [sum_eq_single e]
        · rw [ite_eq_left he]
        · intro f _ hfe
          rw [ite_eq_right (fun hf=>hfe (grid_chamber_unique hf.1 he.1))]
        · simp
      · rw [ite_eq_right h]
        symm
        exact sum_eq_zero (fun e _=>ite_eq_right (fun he=>h ⟨e,he⟩))
    rw [hOne]
    apply sum_congr rfl
    intro e _
    by_cases he : S e
    · simp [he,c,grid_chamber_equal m e e₀,p]
    · simp [he,probability_const]
  have hTotal := hs (fun _=>True)
  simp only [and_true,sum_const,card_univ,nsmul_eq_mul,ite_true] at hTotal
  simp_rw [grid_chamber_iff_exists] at hTotal
  rw [hs B,hTotal]
  unfold probability
  simp only [uniformFinite]
  have hn : (Fintype.card (GridRank E):ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : B e
  · rw [ite_eq_left he,ite_eq_left he]
    field_simp
  · rw [ite_eq_right he,ite_eq_right he,mul_zero]

#print axioms grid_probability_any_tie
#print axioms grid_rank_fibre_uniform_scaled
end
end JSP960.TerminalDegreeAdaptive
