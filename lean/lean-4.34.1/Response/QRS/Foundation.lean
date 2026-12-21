module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Finite Query–Response Systems

A mass table sees the joint mass of a hidden answer and its record.
Merging two possible records at one independent slot before or after
the response is the only algebraic axiom.  No regularity assumption is
needed: nonnegativity makes every additive ray monotone.
-/
open scoped NNReal BigOperators Classical
open Finset Function
noncomputable section
namespace Response.QRS

abbrev Mass (A : Type*) := A → ℝ≥0
abbrev Table {J : Type*} (A : J → Type*) (B : Type*) := (∀ j,A j) → Mass B

variable {J : Type*} {A : J→Type*} {B : Type*}

def unit {X : Type*} (a : X) : Mass X := fun x => if x=a then 1 else 0

def MergeLaw [DecidableEq J] (T : ((j : J)→Mass (A j))→Mass B) : Prop :=
  ∀ x j u v, T (update x j (u+v))=T (update x j u)+T (update x j v)

def tableOf (T : ((j : J)→Mass (A j))→Mass B) : Table A B :=
  fun a => T (fun j => unit (a j))

/-- Positivity, rather than assumed continuity, excludes exotic additive
responses on a single mass ray. -/
theorem additive_ray (f : ℝ≥0→ℝ≥0) (h : ∀ x y,f (x+y)=f x+f y) (x : ℝ≥0) :
    f x=x*f 1 := by
  have hz : f 0=0 := by
    have he := h 0 0
    exact add_left_cancel (show f 0+f 0=f 0+0 by simpa using he.symm)
  have mono : Monotone f := by
    intro a b hab
    rw [← add_tsub_cancel_of_le hab, h]
    exact le_self_add
  have nat (n : ℕ) (y : ℝ≥0) : f ((n:ℝ≥0)*y)=(n:ℝ≥0)*f y := by
    induction n with
    | zero => simp [hz]
    | succ n ih => simp [Nat.cast_succ,add_mul,h,ih]
  let c : ℝ := f 1
  let X : ℝ := x
  let F : ℝ := f x
  have hb (n : ℕ) : |(n:ℝ)*(F-X*c)|≤c := by
    let m := ⌊(n:ℝ)*X⌋₊
    have hx : 0≤(n:ℝ)*X := by exact mul_nonneg (Nat.cast_nonneg _) x.coe_nonneg
    have hl : (m:ℝ)≤(n:ℝ)*X := Nat.floor_le hx
    have hu : (n:ℝ)*X<(m:ℝ)+1 := Nat.lt_floor_add_one _
    have h₁ : (m:ℝ)*c≤(n:ℝ)*F := by
      have he : (m:ℝ≥0)*1≤(n:ℝ≥0)*x := by exact_mod_cast (show (m:ℝ)*1≤(n:ℝ)*X by simpa using hl)
      have ht := mono he
      rw [nat,nat] at ht
      exact_mod_cast ht
    have h₂ : (n:ℝ)*F≤((m:ℝ)+1)*c := by
      have he : (n:ℝ≥0)*x≤((m+1:ℕ):ℝ≥0)*1 := by
        exact_mod_cast (show (n:ℝ)*X≤(((m+1:ℕ):ℝ))*1 by simpa using hu.le)
      have ht := mono he
      rw [nat,nat] at ht
      exact_mod_cast ht
    have hc : 0≤c := (f 1).coe_nonneg
    have hl' := mul_le_mul_of_nonneg_right hl hc
    have hu' := mul_le_mul_of_nonneg_right hu.le hc
    rw [abs_le]
    constructor <;> nlinarith only [h₁,h₂,hl',hu']
  by_contra hn
  have hd : 0 < |F-X*c| := abs_pos.mpr (fun e => hn (NNReal.eq (by change F=X*c; linarith)))
  obtain ⟨n,hn'⟩ := exists_nat_gt (c/|F-X*c|)
  have hh := (div_lt_iff₀ hd).mp hn'
  have hh' := hb n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh'
  exact hh.not_ge hh'

def multilinearOf [dec : DecidableEq J] (T : ((j : J)→Mass (A j))→Mass B) (h : MergeLaw T) :
    MultilinearMap (RingHom.id ℝ≥0) (fun j => Mass (A j)) (Mass B) where
  toFun := T
  map_update_add' := @fun d x j u v => by
    have hd : d=dec := Subsingleton.elim _ _
    subst d
    exact h x j u v
  map_update_smul' := @fun d x j r y => by
    have hd : d=dec := Subsingleton.elim _ _
    subst d
    funext b
    let f (t : ℝ≥0) := T (update x j (t • y)) b
    have h' (s t : ℝ≥0) : f (s+t)=f s+f t := by
      unfold f
      rw [add_smul,h x j (s • y) (t • y)]
      rfl
    simpa only [f,one_smul,RingHom.id_apply,Pi.smul_apply,smul_eq_mul] using additive_ray f h' r

variable [Fintype J] [∀ j,Fintype (A j)] [DecidableEq J]

def evalTable (K : Table A B) (x : (j : J)→Mass (A j)) : Mass B :=
  fun b => ∑ a : (∀ j,A j), (∏ j,x j (a j))*K a b

theorem basis_expansion {X : Type*} [Fintype X] (x : Mass X) :
    x=∑ a : X,x a • unit a := by
  funext a
  simp [unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem merge_table_representation
    (T : ((j : J)→Mass (A j))→Mass B) (h : MergeLaw T) :
    T = evalTable (tableOf T) := by
  let M := multilinearOf T h
  funext x
  calc
    T x = M (fun j => ∑ a : A j,x j a • unit a) :=
      (show M x=M (fun j => ∑ a : A j,x j a • unit a) from
        congrArg M (funext (fun j => basis_expansion (x j))))
    _ = ∑ a : (∀j,A j), M (fun j => x j (a j) • unit (a j)) := M.map_sum _
    _ = evalTable (tableOf T) x := by
      funext b
      simp only [evalTable,MultilinearMap.map_smul_univ,RingHom.id_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rfl

theorem table_pure (K : Table A B) (a : ∀ j,A j) :
    evalTable K (fun j => unit (a j))=K a := by
  funext b
  unfold evalTable
  rw [Finset.sum_eq_single a]
  · simp [unit]
  · intro t _ h
    have ht : ∃ j,t j≠a j := Function.ne_iff.mp h
    obtain ⟨j,hj⟩ := ht
    rw [Finset.prod_eq_zero (mem_univ j) (show unit (a j) (t j)=0 by simp [unit,hj]),zero_mul]
  · simp

theorem table_unique (K L : Table A B) (h : evalTable K=evalTable L) : K=L := by
  funext a
  exact (table_pure K a).symm.trans ((congrFun h (fun j => unit (a j))).trans (table_pure L a))

omit [∀ j, Fintype (A j)] in
theorem prod_updated (x : (j : J)→Mass (A j)) (a : ∀ j,A j)
    (j : J) (y : Mass (A j)) :
    (∏ i,(update x j y) i (a i)) =
      y (a j)*∏ i∈univ.erase j,x i (a i) := by
  rw [← Finset.mul_prod_erase univ (fun i => (update x j y) i (a i)) (mem_univ j)]
  rw [update_self]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by rw [update_of_ne (mem_erase.mp hi).1])

theorem table_merge (K : Table A B) : MergeLaw (evalTable K) := by
  intro x j u v
  funext b
  simp only [evalTable,prod_updated,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem merge_iff_unique_table
    (T : ((j : J)→Mass (A j))→Mass B) :
    MergeLaw T ↔ ∃! K : Table A B,T=evalTable K := by
  constructor
  · intro h
    refine ⟨tableOf T, merge_table_representation T h,?_⟩
    intro K hK
    exact table_unique _ _ (hK.symm.trans (merge_table_representation T h))
  · rintro ⟨K,hK,_⟩
    rw [hK]
    exact table_merge K


omit [∀ j, Fintype (A j)] in
/-- Independent refinements commute with the weighted output on the
genuine finite fibre of a coarse product report. -/
theorem merge_record_fibres
    (T : ((j : J)→Mass (A j))→Mass B) (h : MergeLaw T)
    {R : J→Type*} (s : (j : J)→Finset (R j)) (f : (j : J)→R j→Mass (A j)) :
    T (fun j => ∑ r∈s j,f j r) =
      ∑ r∈Fintype.piFinset s,T (fun j => f j (r j)) :=
  (multilinearOf T h).map_sum_finset f s

variable [Fintype B]

def massTotal (x : Mass B) : ℝ≥0 := ∑ b,x b

def normalizeMass (x : Mass B) : Mass B := fun b => x b/massTotal x

theorem normalized_weighted (x : Mass B) (b : B) :
    massTotal x * normalizeMass x b=x b := by
  by_cases h : massTotal x=0
  · have h' : x b≤massTotal x :=
      Finset.single_le_sum (s:=univ) (f:=x) (fun _ _ => zero_le) (mem_univ b)
    have hz : x b=0 := le_antisymm (h ▸ h') (zero_le)
    simp [h,hz]
  · unfold normalizeMass
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ (x b) h

omit [∀ j, Fintype (A j)] in
/-- Bayes gluing on a report fibre: do not average the detached
normalized answers.  When a report mass is zero the weighted test
is still exactly zero. -/
theorem refinement_barycentre
    (T : ((j : J)→Mass (A j))→Mass B) (h : MergeLaw T)
    {R : J→Type*} (s : (j : J)→Finset (R j)) (f : (j : J)→R j→Mass (A j)) (b : B) :
    (∑ r∈Fintype.piFinset s,massTotal (T (fun j => f j (r j))) *
      normalizeMass (T (fun j => f j (r j))) b) =
      T (fun j => ∑ r∈s j,f j r) b := by
  simp only [normalized_weighted]
  simpa only [Finset.sum_apply] using congrArg (fun x => x b) (merge_record_fibres T h s f).symm

def realizationCap (K : Table A B) : ℝ≥0 := 1+∑ a : (∀ j,A j),massTotal (K a)

theorem realizationCap_pos (K : Table A B) : 0<realizationCap K :=
  lt_of_lt_of_le zero_lt_one (le_self_add)

theorem column_mass_le (K : Table A B) (a : ∀ j,A j) : massTotal (K a)≤realizationCap K :=
  (Finset.single_le_sum (s:=univ) (f:=fun a => massTotal (K a))
    (fun _ _ => zero_le) (mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

/-- One positive global rescaling makes the table a selection-and-output
kernel; the extra output value is rejection. -/
def realizeColumn (K : Table A B) (a : ∀ j,A j) : Mass (Option B)
  | none => 1-massTotal (K a)/realizationCap K
  | some b => K a b/realizationCap K

theorem realizeColumn_total (K : Table A B) (a : ∀ j,A j) :
    massTotal (realizeColumn K a)=1 := by
  unfold massTotal
  rw [Fintype.sum_option]
  change (1-massTotal (K a)/realizationCap K)+
    (∑ b, K a b/realizationCap K)=1
  have hs : (∑ b,K a b/realizationCap K)=massTotal (K a)/realizationCap K := by
    simp only [massTotal,div_eq_mul_inv,Finset.sum_mul]
  rw [hs]
  exact tsub_add_cancel_of_le ((div_le_one (realizationCap_pos K)).mpr (column_mass_le K a))

theorem realize_weighted (K : Table A B) (x : (j : J)→Mass (A j)) (b : B) :
    realizationCap K * (∑ a : (∀ j,A j), (∏ j,x j (a j))*realizeColumn K a (some b)) =
      evalTable K x b := by
  rw [evalTable,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change realizationCap K * ((∏ j,x j (a j))*(K a b/realizationCap K))=_
  rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ (realizationCap_pos K).ne']

end Response.QRS

#print axioms Response.QRS.additive_ray
#print axioms Response.QRS.merge_iff_unique_table

#print axioms Response.QRS.refinement_barycentre
#print axioms Response.QRS.realizeColumn_total
#print axioms Response.QRS.realize_weighted
