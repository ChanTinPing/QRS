module

public import CriticalQueryActualLateNativeCorePoissonByLength
public import CriticalQueryActualLateNativeCyclicPGWPoissonShrink
public import CriticalQueryActualLateNativeCyclicKey
@[expose] public section

namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable Reference FixedSample
open scoped Classical
noncomputable section
universe u v

def nativePoissonPathEquiv {X : Type u} : (n : ℕ)→Path X n≃(Fin n→X)
  | 0 => ⟨fun _=>Fin.elim0,fun _=>PUnit.unit,fun x=>by cases x; rfl,
      fun _=>funext (fun i=>Fin.elim0 i)⟩
  | n+1 => ((Equiv.refl X).prodCongr (nativePoissonPathEquiv n)).trans (Fin.consEquiv (fun _=>X))

private theorem native_inhomogeneous_path_mass (W m : ℕ) (a : Fin m→ℝ) (ha : ∀i,0≤a i)
    (w : Path (Option (Fin (W+2))) m) :
    (inhomogeneousPoissonTape W m a ha).mass w=
      ∏ i,(window (a i) (ha i) (W+2)).mass (nativePoissonPathEquiv m w i) := by
  induction m with
  | zero => cases w; simp [inhomogeneousPoissonTape,nilLaw]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    change (window (a 0) (ha 0) (W+2)).mass w.1 *
      (inhomogeneousPoissonTape W m (a∘Fin.succ) (fun i=>ha i.succ)).mass w.2=_
    rw [ih]
    rfl

variable {I : Type u} {L : Type v} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
abbrev nativePoissonFibre (f : I→L) (l : L) : Type u := {i : I // f i=l}

def nativePoissonFibreCard (f : I→L) (l : L) : ℕ :=
  Fintype.card (nativePoissonFibre f l)

def nativePoissonFibreIndex (f : I→L) (l : L) : Fin (nativePoissonFibreCard f l)≃nativePoissonFibre f l :=
  (Fintype.equivFin _).symm

def nativePoissonGroupedTapes {X : Type*} (f : I→L) :
    (I→X) ≃ (∀ l,Path X (nativePoissonFibreCard f l)) :=
  ((Equiv.piCongrLeft (fun _ : I=>X) (Equiv.sigmaFiberEquiv f)).symm.trans
    (Equiv.piCurry fun _ _=>X)).trans (Equiv.piCongrRight fun l=>
      (Equiv.piCongrLeft (fun _=>X) (nativePoissonFibreIndex f l)).symm.trans (nativePoissonPathEquiv _).symm)

omit [DecidableEq I] [Fintype L] in
theorem native_poisson_grouped_tapes_letter {X : Type*} (f : I→L) (x : I→X)
    (l : L) (i : Fin (nativePoissonFibreCard f l)) :
    nativePoissonPathEquiv _ (nativePoissonGroupedTapes f x l) i =
      x (nativePoissonFibreIndex f l i).val := by
  unfold nativePoissonGroupedTapes
  simp only [Equiv.trans_apply,Equiv.piCongrRight_apply,Pi.map,Equiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 3000000 in
theorem native_poisson_partition_aggregation (f : I→L) (W : ℕ) (a : I→ℝ) (ha : ∀ i,0≤a i) :
    mapLaw (piLaw fun i=>window (a i) (ha i) (W+2))
      (fun x=>outputColors (nativePoissonFibreCard f) W (nativePoissonGroupedTapes f x))=
    poiColors (fun l=>∑ i : nativePoissonFibre f l,a i.val)
      (fun l=>sum_nonneg (s:=(univ : Finset (nativePoissonFibre f l))) (fun i _=>ha i.val)) W := by
  let a' := fun l (i : Fin (nativePoissonFibreCard f l))=>a (nativePoissonFibreIndex f l i).val
  let ha' := fun l (i : Fin (nativePoissonFibreCard f l))=>ha (nativePoissonFibreIndex f l i).val
  let A := piLaw fun i=>window (a i) (ha i) (W+2)
  let B := depPiLaw fun l=>inhomogeneousPoissonTape W (nativePoissonFibreCard f l) (a' l) (ha' l)
  let m := nativePoissonGroupedTapes (X:=Option (Fin (W+2))) f
  have hLaw : mapLaw A m=B := by
    apply eqLaw_of_mass
    funext y
    rw [forest_planted_map_mass_event]
    have hEq : (fun x=>m x=y)=(fun x=>x=m.symm y) := by
      funext x
      exact propext (m.apply_eq_iff_eq_symm_apply)
    rw [hEq,native_eventProb_atom_mass]
    change (∏ i,(window (a i) (ha i) (W+2)).mass (m.symm y i)) =
      ∏ l,(inhomogeneousPoissonTape W (nativePoissonFibreCard f l) (a' l) (ha' l)).mass (y l)
    simp_rw [native_inhomogeneous_path_mass]
    rw [show (∏ i,(window (a i) (ha i) (W+2)).mass (m.symm y i)) =
        ∏ z : Sigma (nativePoissonFibre f),
          (window (a z.2.val) (ha z.2.val) (W+2)).mass (m.symm y z.2.val) from
        (Fintype.prod_equiv (Equiv.sigmaFiberEquiv f) _ _ (fun _=>rfl)).symm,Fintype.prod_sigma]
    apply prod_congr rfl
    intro l _
    refine Fintype.prod_equiv (nativePoissonFibreIndex f l).symm _ _ ?_
    intro i
    let j := (nativePoissonFibreIndex f l).symm i
    change _=(window (a' l j) (ha' l j) (W+2)).mass (nativePoissonPathEquiv _ (y l) j)
    have hl := native_poisson_grouped_tapes_letter f (m.symm y) l j
    change nativePoissonPathEquiv _ (m (m.symm y) l) j=_ at hl
    rw [m.apply_symm_apply] at hl
    have hs : nativePoissonFibreIndex f l j=i := (nativePoissonFibreIndex f l).apply_symm_apply i
    have hm : a' l j=a i.val := congrArg (fun b : nativePoissonFibre f l=>a b.val) hs
    have hv : nativePoissonPathEquiv _ (y l) j=m.symm y i.val :=
      hl.trans (congrArg (fun b : nativePoissonFibre f l=>m.symm y b.val) hs)
    rw [hv]
    simp [window,hm]
  change mapLaw A (fun x=>outputColors (nativePoissonFibreCard f) W (m x))=_
  have hf := mapLaw_composite A m (outputColors (nativePoissonFibreCard f) W)
  rw [←hf,hLaw]
  have h := inhomogeneous_poisson_length_aggregation W (nativePoissonFibreCard f) a' ha'
  change mapLaw B (outputColors (nativePoissonFibreCard f) W)=_ at h
  rw [h]
  have he (l : L) : (∑ i,a' l i)=∑ i : nativePoissonFibre f l,a i.val :=
    Fintype.sum_equiv (nativePoissonFibreIndex f l) _ _ (fun _=>rfl)
  unfold poiColors
  simp_rw [he]

#print axioms native_poisson_partition_aggregation
end
end JSP960.CriticalQuery.Poissonization
