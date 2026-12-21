module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRepeatInitialSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

private theorem off_long_root_initial_repeat_tape_cast
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (s : I)
    (j a b : ℕ) (h : j=a+b+1) :
    (∑ t∈univ.filter (fun t : Fin j→I=>t ⟨a,by omega⟩=s),
      offLongRootEndpointWordWeight P j s s t)=offLongRootInitialRepeatMass P s a b := by
  subst j
  exact off_long_root_initial_repeat_tape_factor P s a b

private theorem off_long_root_positive_repeat_tape_cast
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (s : I)
    (j a b c : ℕ) (h : j=a+b+c+2) :
    (∑ t∈univ.filter (fun t : Fin j→I=>t ⟨a,by omega⟩=t ⟨a+b+1,by omega⟩),
      offLongRootEndpointWordWeight P j s s t)=offLongRootPositiveRepeatMass P s a b c := by
  subst j
  exact off_long_root_positive_repeat_tape_factor P s a b c

/-- Exact fixed-repeat mass on the original finite closed tape.
There is no indexed terminal duplicate in Fin (j+1). -/
theorem off_long_root_native_repeat_pair_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (s : I) (j : ℕ) (b c : Fin (j+1)) (hbc : b<c) :
    (∑ w∈univ.filter (fun w : Fin j→I=>Fin.cons (α := fun _ : Fin (j+1) => I) s w b=Fin.cons (α := fun _ : Fin (j+1) => I) s w c),
       offLongRootEndpointWordWeight P j s s w) =
      ∑ y : I,(P^b.val) s y*(P^(c.val-b.val)) y y*(P^(j+1-c.val)) y s := by
  have hN : b.val<c.val := hbc
  have hb := b.isLt
  have hc := c.isLt
  by_cases hB : b.val=0
  · let a := c.val-1
    let d := j-c.val
    have hj : j=a+d+1 := by dsimp [a,d]; omega
    have eb : b=0 := Fin.ext hB
    have ec : c=(⟨a,by dsimp [a]; omega⟩ : Fin j).succ :=
      Fin.ext (by dsimp [a]; omega)
    have h₀ : c.val-b.val=a+1 := by dsimp [a]; omega
    have h₁ : j+1-c.val=d+1 := by dsimp [d]; omega
    rw [h₀,h₁,hB,pow_zero]
    have hSum :
        (∑ y : I,(1 : Matrix I I ℝ) s y*(P^(a+1)) y y*(P^(d+1)) y s) =
          (P^(a+1)) s s*(P^(d+1)) s s := by
      simp [Matrix.one_apply,ite_mul,zero_mul]
    rw [hSum,←off_long_root_initial_repeat_matrix P s a d]
    rw [eb,ec]
    simpa only [Fin.cons_zero,Fin.cons_succ,eq_comm (a:=s)] using
      off_long_root_initial_repeat_tape_cast P s j a d hj
  · let a := b.val-1
    let d := c.val-b.val-1
    let f := j-c.val
    have hj : j=a+d+f+2 := by dsimp [a,d,f]; omega
    have eb : b=(⟨a,by dsimp [a]; omega⟩ : Fin j).succ := Fin.ext (by dsimp [a]; omega)
    have ec : c=(⟨a+d+1,by dsimp [a,d]; omega⟩ : Fin j).succ :=
      Fin.ext (by dsimp [a,d]; omega)
    have h₀ : b.val=a+1 := by dsimp [a]; omega
    have h₁ : c.val-b.val=d+1 := by dsimp [d]; omega
    have h₂ : j+1-c.val=f+1 := by dsimp [f]; omega
    rw [h₁,h₀,h₂,←off_long_root_positive_repeat_matrix P s a d f]
    have hCast := off_long_root_positive_repeat_tape_cast P s j a d f hj
    convert hCast using 1
    apply congrArg (fun Q : Finset (Fin j→I) => ∑ w∈Q,offLongRootEndpointWordWeight P j s s w)
    ext w
    simp only [Finset.mem_filter]
    have hbRead := congrArg (Fin.cons (α := fun _ : Fin (j+1) => I) s w) eb
    have hcRead := congrArg (Fin.cons (α := fun _ : Fin (j+1) => I) s w) ec
    rw [Fin.cons_succ] at hbRead hcRead
    rw [hbRead,hcRead]

/-- The original filter is paid via its exact matrix contraction.
Both zero-length outside factors remain legitimate, but their sum
is positive since c is never the final fixed closure. -/
theorem off_long_root_native_repeat_pair_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (s : I) (j K : ℕ) (b c : Fin (j+1)) (hbc : b<c)
    (h d C : ℝ) (hh : 0<h) (hd : 0<d) (hC : 0≤C) (hLong : 2*K≤j+1)
    (hNonneg : ∀ k x y,0≤(P^k) x y)
    (hEntry : ∀ k,0<k→k≤j+1→∀ x y,(P^k) x y≤C/h)
    (hMixed : ∀ k,K≤k→k≤j+1→∀ x y,(P^k) x y≤C/d) :
    (∑ w∈univ.filter (fun w : Fin j→I=>Fin.cons (α := fun _ : Fin (j+1) => I) s w b=Fin.cons (α := fun _ : Fin (j+1) => I) s w c),
       offLongRootEndpointWordWeight P j s s w) ≤ C^2/(d*h) := by
  rw [off_long_root_native_repeat_pair_eq P s j b c hbc]
  have hc := c.isLt
  apply off_native_root_closed_collision_pay (fun k=>(P^k)) s (j+1) b.val c.val K h d C
    hh hd hC hbc (by omega) (by omega) hLong hNonneg _ hEntry hMixed
  change (∑ y : I,(P^b.val) s y*(P^(j+1-c.val)) y s) =
    (P^(b.val+(j+1-c.val))) s s
  rw [pow_add,Matrix.mul_apply]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
