module

public import CriticalQueryTrueResidualForestNativeCorePlantedPoissonReference
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_pgw_literal_count_row (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Option (Fin (W+3)))) (a : Fin (W+3))
    (hl : 0<forestPlantedVisibleWidth s W h) (ha : a.val<W+2) :
    (forestPlantedVisibleKernel s W μ hμ h).mass (some a) =
      Real.exp (-μ)*μ^a.val/(a.val.factorial:ℝ) := by
  unfold forestPlantedVisibleKernel
  rw [ite_eq_right hl.ne']
  rw [forest_planted_map_mass_event]
  simp only [Option.some.injEq,native_eventProb_atom_mass]
  rw [forest_planted_exact_poisson_count_reference,forest_planted_map_mass_event]
  have hh : (fun z=>forestPoissonCountClip W z=a)=
      (fun z=>z=some (⟨a.val,ha⟩ : Fin (W+2))) := by
    funext z
    apply propext
    cases z with
    | none =>
      constructor
      · intro H
        have hh : W+2=a.val := congrArg Fin.val H
        omega
      · intro h
        cases h
    | some b =>
      simp only [Option.some.injEq]
      constructor
      · intro H
        apply Fin.ext
        exact congrArg (fun x : Fin (W+3)=>x.val) H
      · intro H
        apply Fin.ext
        exact congrArg (fun x : Fin (W+2)=>x.val) H
  rw [hh,native_eventProb_atom_mass]
  rfl

def nativePgwLiteralTapeGood (s W : ℕ) (h : List (Option (Fin (W+3)))) :
    (n : ℕ)→Path (Option (Fin (W+3))) n→Prop
  | 0,_=>True
  | n+1,w=>
    (match w.1 with
    | none=>forestPlantedVisibleWidth s W h=0
    | some a=>0<forestPlantedVisibleWidth s W h ∧ a.val<W+2) ∧
    nativePgwLiteralTapeGood s W (w.1::h) n w.2

def nativePgwLiteralSizes (W : ℕ) : (n : ℕ)→Path (Option (Fin (W+3))) n→List ℕ
  | 0,_=>[]
  | n+1,w=>match w.1 with
    | none=>nativePgwLiteralSizes W n w.2
    | some a=>a.val::nativePgwLiteralSizes W n w.2

theorem native_pgw_literal_tape_mass (s W n : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Option (Fin (W+3)))) (w : Path (Option (Fin (W+3))) n)
    (hw : nativePgwLiteralTapeGood s W h n w) :
    let js := nativePgwLiteralSizes W n w
    (pathLaw (forestPlantedVisibleKernel s W μ hμ) h n).mass w=
      (Real.exp (-μ))^js.length*μ^js.sum/((js.map (fun a=>(a.factorial:ℝ))).prod) := by
  induction n generalizing h with
  | zero => simp [pathLaw,nilLaw,nativePgwLiteralSizes]
  | succ n ih =>
    rcases w with ⟨x,w⟩
    rw [pathLaw]
    simp only [join]
    simp only [nativePgwLiteralTapeGood] at hw
    have hTail := ih (x::h) w hw.2
    dsimp only at hTail ⊢
    rw [hTail]
    cases x with
    | none =>
      have h0 : forestPlantedVisibleWidth s W h=0 := hw.1
      have hOne : (forestPlantedVisibleKernel s W μ hμ h).mass none=1 := by
        unfold forestPlantedVisibleKernel
        rw [ite_eq_left h0]
        simp [dummy]
      rw [hOne,one_mul]
      rfl
    | some a =>
      have h0 : 0<forestPlantedVisibleWidth s W h ∧ a.val<W+2 := hw.1
      rw [native_pgw_literal_count_row s W μ hμ h a h0.1 h0.2]
      simp only [nativePgwLiteralSizes,List.length_cons,List.sum_cons,List.map_cons,List.prod_cons,
        pow_add,pow_one,div_mul_div_comm]
      congr 1
      ring

#print axioms native_pgw_literal_count_row
#print axioms native_pgw_literal_tape_mass
end
end JSP960.CriticalQuery.FixedSample

