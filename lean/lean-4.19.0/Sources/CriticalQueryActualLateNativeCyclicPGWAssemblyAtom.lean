module

public import CriticalQueryActualLateNativeCyclicPGWFibreMass
public import CriticalQueryActualLateNativeCyclicPGWSeedMass
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativeCyclicCanonicalPgwKernel (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (u : Fin L→Option (Fin r)) : FiniteLaw (Option (NativeLabelledCycleBlock r)) :=
  let ls := nativeCyclicCanonicalSeedList u
  let s := ls.sum
  if nativeCyclicCanonicalSeedLegal u T then
    applyFiniteRandomKernel (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] T) (fun w=>
      if nativeCyclicCanonicalForestLegal r W T s w then
        mapLaw (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W T
          (nativeCyclicCanonicalSeedPairs 0 ls) s w)) nativeCyclicCanvasOptionKey
      else dummy none)
  else dummy none

theorem native_cyclic_canonical_pgw_kernel_eq (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    nativeCyclicCanonicalPgwWithFailure r W T L μ hμ =
      applyFiniteRandomKernel (nativeCyclicCanonicalCountLaw r L μ hμ)
        (nativeCyclicCanonicalPgwKernel r W T L μ hμ) := rfl

theorem native_pgw_kernel_atom_mass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (Q : X→FiniteLaw Y) (y : Y) :
    (applyFiniteRandomKernel P Q).mass y=∑ x,P.mass x*(Q x).mass y := by
  unfold applyFiniteRandomKernel
  rw [forest_planted_map_mass_event]
  unfold eventProb
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [join]
  rw [Finset.sum_eq_single y]
  · exact ite_eq_left rfl
  · intro z _ hz
    exact ite_eq_right hz
  · exact fun h => (h (mem_univ y)).elim

/-- Once successful histories of a labelled key recover the unique ring
profile and inject into the order fibre, all label/count factorials cancel.
The exact remaining geometric work is just the literal key recognizer and
injection, not a further Poisson or density approximation. -/
theorem native_cyclic_pgw_atom_of_recognized_fibre {r W T L : ℕ}
    (μ : ℝ) (hμ : 0≤μ) (C : NativeLabelledCycleBlock r) (j : Fin L→Fin r)
    (ht : (∑ l : Fin L,(l.val+4)*(j l).val)≤C.1.card)
    (hUni : ∀ u,u≠(fun l=>some (j l))→
      (nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C)=0)
    (hRow : (nativeCyclicCanonicalPgwKernel r W T L μ hμ (fun l=>some (j l))).mass (some C) ≤
      (Fintype.card (nativePgwSeedOrderCode (fun l=>(j l).val)):ℝ)*
      ((Real.exp (-μ))^C.1.card*μ^(C.1.card-(∑ l : Fin L,(l.val+4)*(j l).val))/
        (r.descFactorial C.1.card:ℝ))) :
    (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C) ≤
      Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l)-μ*C.1.card)*
      μ^C.1.card/(r.descFactorial C.1.card:ℝ) := by
  let P := nativeCyclicCanonicalCountLaw r L μ hμ
  let Q := nativeCyclicCanonicalPgwKernel r W T L μ hμ
  let v : Fin L→Option (Fin r) := fun l=>some (j l)
  let B := (Fintype.card (nativePgwSeedOrderCode (fun l=>(j l).val)):ℝ)
  let t := ∑ l : Fin L,(l.val+4)*(j l).val
  let s := C.1.card
  have hT : t≤s := ht
  have hsupport : ∑ u,P.mass u*(Q u).mass (some C)=P.mass v*(Q v).mass (some C) := by
    refine sum_eq_single v (fun u _ h=>?_) (fun h=>False.elim (h (mem_univ v)))
    rw [show (Q u).mass (some C)=0 from hUni u h,mul_zero]
  rw [native_cyclic_canonical_pgw_kernel_eq,native_pgw_kernel_atom_mass, hsupport]
  refine (mul_le_mul_of_nonneg_left hRow (P.nonneg v)).trans_eq ?_
  have hSeed : P.mass v*B=Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l))*μ^t :=
    native_pgw_seed_count_mass_with_orbit μ hμ j
  change P.mass v*(B*((Real.exp (-μ))^s*μ^(s-t)/(r.descFactorial s:ℝ)))=_
  rw [←mul_assoc,hSeed,←Real.exp_natCast_mul]
  have hPow : μ^t*μ^(s-t)=μ^s := by rw [←pow_add,Nat.add_sub_of_le hT]
  have hE : Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l))*Real.exp ((s:ℝ)*(-μ))=
      Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l)-μ*(s:ℝ)) := by rw [←Real.exp_add]; congr 1; ring
  calc
    _ = (Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l))*Real.exp ((s:ℝ)*(-μ)))*
      (μ^t*μ^(s-t))/(r.descFactorial s:ℝ) := by ring
    _ = _ := by rw [hE,hPow]

#print axioms native_cyclic_pgw_atom_of_recognized_fibre
end
end JSP960.CriticalQuery.FixedSample

