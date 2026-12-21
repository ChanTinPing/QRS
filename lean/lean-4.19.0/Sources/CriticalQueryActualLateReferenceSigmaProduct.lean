module

public import CriticalQueryActualLateReferenceNested
public import CriticalQueryActualLateChronologicalDebtSum
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section

theorem frozen_path_at_eq_path_equiv {A : Type*} (n : ℕ) (w : Path A n) (i : Fin n) :
    frozenPathAt n w i=pathEquiv A n w i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih w.2 j

theorem fixed_independent_mark_mass_product {A : Type*} [Fintype A] [DecidableEq A] (P : ℕ→FiniteLaw A)
    (n : ℕ) (w : Path A n) :
    (fixedIndependentMarkProduct P n).mass w=∏ i : Fin n,(P i.val).mass (pathEquiv A n w i) := by
  classical
  induction n with
  | zero => cases w; simp [fixedIndependentMarkProduct,nilLaw]
  | succ n ih =>
    let v := takeSnocTape n w
    let a := lastSnocTape n w
    have he : w=snocMarkPath n v a := (frozen_snoc_take_last n w).symm
    rw [he,Fin.prod_univ_castSucc]
    simp_rw [←frozen_path_at_eq_path_equiv,frozen_snoc_path_at_lt,frozen_snoc_path_at_last]
    change _=(∏ i : Fin n,(P i.val).mass (frozenPathAt n v i))*(P n).mass a
    rw [←(show (fixedIndependentMarkProduct P n).mass v=
      ∏ i : Fin n,(P i.val).mass (frozenPathAt n v i) by simp_rw [frozen_path_at_eq_path_equiv]; exact ih v)]
    change (∑ z : Path A n×A,if snocMarkPath n z.1 z.2=snocMarkPath n v a then
      (fixedIndependentMarkProduct P n).mass z.1*(P n).mass z.2 else 0)=_
    rw [sum_eq_single (v,a)]
    · simp
    · intro z _ hz
      refine if_neg (fun hf=>hz (Prod.ext ?_ ?_))
      · simpa only [frozen_take_snoc] using congrArg (takeSnocTape n) hf
      · simpa only [frozen_last_snoc] using congrArg (lastSnocTape n) hf
    · simp

variable {A : Type*} [Fintype A] [DecidableEq A]

def sigmaMarkedReadout {n : ℕ} (S : Fin n→Finset A)
    (z : (Σ i : Fin n, ↥(S i))→Bool) : Path (Finset A) n :=
  (pathEquiv (Finset A) n).symm (fun i=>
    ((univ : Finset ↥(S i)).filter (fun a=>z ⟨i,a⟩=true)).map
      (Function.Embedding.subtype (fun a=>a∈S i)))

theorem sigma_mark_bit_field_product {n : ℕ} (S : ℕ→Finset A)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    mapLaw (bitField (E:=Σ i : Fin n, ↥(S i.val)) q hq hq1)
      (sigmaMarkedReadout (fun i=>S i.val))=
      fixedIndependentMarkProduct (fun i=>iidMarkOnMask (S i) q hq hq1) n := by
  classical
  let I := fun i : Fin n=>↥(S i.val)
  let L := fun i : Fin n=>bitField (E:=I i) q hq hq1
  let Q := fun i=>iidMarkOnMask (S i) q hq hq1
  let f := fun (i : Fin n) (b : I i→Bool)=>
    ((univ : Finset (I i)).filter (fun a=>b a=true)).map (Function.Embedding.subtype (fun a=>a∈S i.val))
  let e : ((Σ i : Fin n,I i)→Bool)≃(∀ i : Fin n,I i→Bool) :=
    { toFun := fun z i a=>z ⟨i,a⟩
      invFun := fun z a=>z a.1 a.2
      left_inv := by intro z; funext a; cases a; rfl
      right_inv := by intro z; rfl }
  apply eqLaw_of_mass
  funext w
  let j := pathEquiv (Finset A) n w
  rw [fixed_independent_mark_mass_product]
  change (∑ z : (Σ i : Fin n,I i)→Bool,if (pathEquiv (Finset A) n).symm (fun i=>f i (e z i))=w then
      (bitField q hq hq1).mass z else 0)=∏ i : Fin n,(Q i.val).mass (j i)
  let T := fun (i : Fin n) (b : I i→Bool)=>if f i b=j i then (L i).mass b else 0
  have hh := Fintype.sum_equiv e
    (fun z=>if (pathEquiv (Finset A) n).symm (fun i=>f i (e z i))=w then
      (bitField q hq hq1).mass z else 0)
    (fun y=>∏ i : Fin n,T i (y i)) ?_
  · rw [hh,←Fintype.prod_sum T]
    apply prod_congr rfl
    intro i _
    change (∑ b,T i b)=(Q i.val).mass (j i)
    unfold Q iidMarkOnMask iidExactMarkSet
    rw [map_comp_law]
    rfl
  · intro z
    change (if (pathEquiv (Finset A) n).symm (fun i=>f i (e z i))=w then
      (bitField q hq hq1).mass z else 0)=∏ i,T i (e z i)
    have he : ((pathEquiv (Finset A) n).symm (fun i=>f i (e z i))=w)↔∀ i,f i (e z i)=j i := by
      rw [Equiv.symm_apply_eq,funext_iff]
    by_cases h : ∀ i,f i (e z i)=j i
    · rw [if_pos (he.mpr h)]
      change (∏ a : Σ i : Fin n,I i, bernWeight q (z a))=∏ i,T i (e z i)
      rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro i _
      exact (if_pos (h i)).symm
    · rw [if_neg (fun hh=>h (he.mp hh))]
      push_neg at h
      obtain ⟨i,hi⟩:=h
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

#print axioms sigma_mark_bit_field_product
end
end JSP960.CriticalQuery.FixedSample

