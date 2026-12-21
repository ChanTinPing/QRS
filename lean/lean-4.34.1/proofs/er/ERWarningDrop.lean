module

public import ERWarningLaw
@[expose] public section

/-! Removing designated sockets from the actual free word. The
conditioned two-blank experiment has an exact exterior numerator. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

def put (b : Fin (n+1)) (a : Option (Fin k)) (x : Word k n) : Word k (n+1) :=
  b.insertNth (α:=fun _ => Option (Fin k)) a x

def tail {X : Type} (b : Fin (n+1)) (x : Fin (n+1) → X) := fun c => x (b.succAbove c)

theorem product_drop (u : Inputs (n+1)) (b : Fin (n+1)) (f : Word k (n+1) → ℝ) :
    avg (product hk u) f = avg (theta hk (u b)) (fun a =>
      avg (product hk (tail b u)) (fun x => f (put b a x))) := by
  let e := Fin.insertNthEquiv (fun _ => Option (Fin k)) b
  rw [avg,← Equiv.sum_comp e,Fintype.sum_prod_type,avg]
  refine sum_congr rfl fun a _ => ?_
  rw [avg,mul_sum]
  apply sum_congr rfl
  intro x _
  change (∏ j, (theta hk (u j)).w (put b a x j)) * f (put b a x) = _
  rw [Fin.prod_univ_succAbove _ b]
  simp only [put,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc]
  rfl

theorem without_put (b : Fin (n+1)) (a : Option (Fin k)) (x : Word k n) :
    without (put b a x) b = physicalMissing x := by
  ext c
  simp only [without,mem_filter,mem_univ,true_and,mem_missing]
  constructor
  · intro h j
    simpa [put] using h (b.succAbove j) (Fin.succAbove_ne _ _)
  · intro h j ne
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
    simpa [put] using h i

theorem missing_put (b : Fin (n+1)) (a : Option (Fin k)) (x : Word k n) :
    physicalMissing (put b a x) = eraseNamed a (physicalMissing x) := by
  ext c
  rw [mem_missing,Fin.forall_iff_succAbove b]
  cases a <;> simp [eraseNamed,put,mem_missing,ne_comm]

theorem blank_drop (u : Inputs (n+1)) (b : Fin (n+1)) (f : Word k (n+1) → ℝ) :
    avg (product hk u) (fun w => if w b = none then f w else 0) =
      (u b).val * avg (product hk (tail b u)) (fun x => f (put b none x)) := by
  rw [product_drop hk u b,avg,Fintype.sum_option,theta_blank]
  simp [put]

def twoBlank (u : Inputs (n+2)) (b : Fin (n+2)) (c : Fin (n+1)) (x y : Fin k) :=
  avg (conditional hk u) (fun w =>
    if w b = none ∧ w (b.succAbove c) = none ∧ x ∈ physicalMissing w ∧ y ∈ physicalMissing w
    then 1 else 0)

theorem twoBlank_eq (u : Inputs (n+2)) (b : Fin (n+2)) (c : Fin (n+1))
    (x y : Fin k) (ne : x ≠ y) :
    twoBlank hk u b c x y =
      (u b).val * ((u (b.succAbove c)).val *
        avoiding k 2 (inputs (tail c (tail b u)))) / ER.Z k (inputs u) := by
  let event := fun w : Word k (n+2) =>
    if w (b.succAbove c) = none then missed ({x,y} : State k) (physicalMissing w) else 0
  have eq : twoBlank hk u b c x y =
      avg (product hk u) (fun w => if w b = none then event w else 0) / ER.Z k (inputs u) := by
    rw [twoBlank,avg,avg,sum_div]
    refine sum_congr rfl fun w _ => ?_
    have alive' (h : x ∈ physicalMissing w) : ER.live (physicalMissing w) = 1 :=
      ite_eq_right (card_pos.mpr ⟨x,h⟩).ne'
    by_cases h : x ∈ physicalMissing w
    · by_cases hb : w b = none <;> by_cases hc : w (b.succAbove c) = none <;>
        by_cases hy : y ∈ physicalMissing w <;>
        simp [conditional,h,alive' h,hb,hc,hy,event,missed,insert_subset_iff]
    simp [event,missed,h,insert_subset_iff]
  rw [eq,blank_drop]
  have e (x' : Word k (n+1)) : event (put b none x') =
      if x' c = none then missed ({x,y} : State k) (physicalMissing x') else 0 := by
    simp only [event,missing_put,eraseNamed]
    simp [put]
  simp_rw [e]
  rw [blank_drop]
  simp only [missing_put,eraseNamed,product_eval,all_missed hk]
  simp [ne,tail]

#print axioms twoBlank_eq
end Response.ERLower.WordKernel
