module

public import Response.SAT.Cap
public import Response.SAT.Bin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-! The complex bidisk generating vectors in the actual pair-moment norm. -/

noncomputable section
namespace Response.SATSign
open Response.SAT (Index reversePowers bin bin_formula)
open Response.Observation (coeff)
open Finset

def nullRadialVector (p x : ℂ) (i : Index) : ℂ :=
  ((i.1+2:ℕ):ℂ)*((i.1+1:ℕ):ℂ)*p^i.1*x^i.2

private theorem norm_sq_lt_one {z : ℂ} (hz : ‖z‖<1) : ‖(‖z‖^2:ℝ)‖<1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_lt_one₀ (norm_nonneg z) hz (by decide)

private theorem radial_geometric (p : ℂ) (hp : ‖p‖<1) :
    HasSum (fun j : ℕ=>((j:ℝ)+2)*((j:ℝ)+1)*(‖p‖^2)^j) (2/(1-‖p‖^2)^3) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 2 (norm_sq_lt_one hp)).mul_left 2
  rw [mul_one_div] at hs
  refine hs.congr_fun (fun j=>?_ )
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The exact weighted squared norm of the generating vector. This
proves membership in the moment lattice for every point of the bidisk. -/
theorem nullRadialVector_norm_hasSum {p x : ℂ} (hp : ‖p‖<1) (hx : ‖x‖<1) :
    HasSum (fun i : Index=>coeff i.1*‖nullRadialVector p x i‖^2)
      (2/((1-‖p‖^2)^3*(1-‖x‖^2))) := by
  let f (j : ℕ) := ((j:ℝ)+2)*((j:ℝ)+1)*(‖p‖^2)^j
  let g (t : ℕ) := (‖x‖^2)^t
  have hf : HasSum f (2/(1-‖p‖^2)^3) := radial_geometric p hp
  have hg : HasSum g (1/(1-‖x‖^2)) := by
    simpa only [one_div] using hasSum_geometric_of_norm_lt_one (norm_sq_lt_one hx)
  have hfg : Summable (fun i : Index=>f i.1*g i.2) := by
    apply (summable_prod_of_nonneg (fun i => show 0≤f i.1*g i.2 by unfold f g; positivity)).mpr
    refine ⟨fun j => (hg.mul_left (f j)).summable,?_⟩
    simp_rw [tsum_mul_left, hg.tsum_eq]
    exact (hf.mul_right (1/(1-‖x‖^2))).summable
  have hs := hf.mul hg hfg
  rw [mul_one_div, div_div] at hs
  refine hs.congr_fun fun i=>?_
  unfold f g nullRadialVector coeff
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  push_cast
  rw [← pow_mul ‖p‖ 2 i.1, ← pow_mul ‖x‖ 2 i.2]
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm i.1 2, Nat.mul_comm i.2 2]
  have h₁ : (i.1:ℝ)+1≠0 := by positivity
  have h₂ : (i.1:ℝ)+2≠0 := by positivity
  field_simp [h₁,h₂]

def nullRadialJet (k : ℕ) (p x : ℂ) (i : Index) : ℂ :=
  iteratedDeriv k (fun q => nullRadialVector q x i) p

theorem nullRadialJet_eq (k : ℕ) (p x : ℂ) (i : Index) :
    nullRadialJet k p x i =
      ((i.1+2:ℕ):ℂ)*((i.1+1:ℕ):ℂ)*(i.1.descFactorial k:ℂ)*p^(i.1-k)*x^i.2 := by
  unfold nullRadialJet nullRadialVector
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  ring

theorem nullRadialJet_diagonal (k : ℕ) (p : ℂ) (i : Index) :
    nullRadialJet k p p i =
      ((i.1+2:ℕ):ℂ)*((i.1+1:ℕ):ℂ)*(i.1.descFactorial k:ℂ)*p^(i.1+i.2-k) := by
  rw [nullRadialJet_eq]
  by_cases h : k ≤ i.1
  · set A := ((i.1+2:ℕ):ℂ)*((i.1+1:ℕ):ℂ)*(i.1.descFactorial k:ℂ)
    rw [mul_assoc A, ← pow_add, show i.1-k+i.2=i.1+i.2-k by omega]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp

/-- Taking a coefficient of the diagonal analytic curve isolates exactly
one count of the lattice. The shift by two in the physical count is
already present in the first lattice coordinate. -/
theorem nullRadialJet_diagonal_coefficient {k N : ℕ} (hN : k≤N) (i : Index) :
    iteratedDeriv (N-k) (fun p : ℂ => nullRadialJet k p p i) 0 =
      if i.1+i.2=N then
        ((i.1+2:ℕ):ℂ)*((i.1+1:ℕ):ℂ)*(i.1.descFactorial k:ℂ)*((N-k).factorial:ℂ) else 0 := by
  simp_rw [nullRadialJet_diagonal]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hk : k ≤ i.1
  · by_cases he : i.1+i.2=N
    · simp [he]
    · have h : N-k≠i.1+i.2-k := by omega
      simp [he,h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hk)]
    simp

def nullRadialCountVector (N : ℕ) (k j : Fin (N+1)) : ℂ :=
  ((j.val+2:ℕ):ℂ)*((j.val+1:ℕ):ℂ)*(j.val.descFactorial k.val:ℂ)

theorem nullRadialCountVector_coefficient (N : ℕ) (k j : Fin (N+1)) :
    iteratedDeriv (N-k.val) (fun p : ℂ => nullRadialJet k.val p p (j.val,N-j.val)) 0 =
      nullRadialCountVector N k j*((N-k.val).factorial:ℂ) := by
  have hk := k.isLt
  have hj := j.isLt
  rw [nullRadialJet_diagonal_coefficient (by omega), ite_eq_left (by dsimp; omega)]
  rfl

/-- At each physical count N+2 the diagonal derivatives form a triangular
basis, with factorial diagonal entries after the lattice weights. -/
theorem nullRadialCountVector_independent (N : ℕ) :
    LinearIndependent ℂ (nullRadialCountVector N) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hzero : ∀ k : ℕ, ∀ i : Fin (N+1), i.val=k → a i=0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have hAt := congrFun ha i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hAt
      rw [Finset.sum_eq_single i ?_ (fun hi' => (hi' (Finset.mem_univ _)).elim)] at hAt
      · apply (mul_eq_zero.mp hAt).resolve_right
        unfold nullRadialCountVector
        rw [Nat.descFactorial_self]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      · intro b _ hbi
        by_cases hlt : b.val<k
        · rw [ih b.val hlt b rfl,zero_mul]
        · have hb : b.val≠i.val := fun h => hbi (Fin.ext h)
          have hgt : i.val<b.val := by omega
          simp [nullRadialCountVector,Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  exact fun i=>hzero i.val i rfl

theorem nullRadialCountVector_span (N : ℕ) :
    Submodule.span ℂ (Set.range (nullRadialCountVector N))=⊤ :=
  (nullRadialCountVector_independent N).span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card ℂ).symm

private theorem radial_bin_derivative (p : ℝ) (s : ℕ) :
    (∑ i∈range (s+1), bin s i*(i.descFactorial 2:ℝ)*p^(i-2)) =
      (s.descFactorial 2:ℝ)*(1-p)^(s-2) := by
  have hD (i : ℕ) (_ : i∈range (s+1)) : ContDiffAt ℝ 2 (fun q : ℝ=>bin s i*q^i) p := by
    fun_prop
  have hL : iteratedDeriv 2 (fun q : ℝ=>(1-q)^s) p =
      (s.descFactorial 2:ℝ)*(1-p)^(s-2) := by
    rw [iteratedDeriv_comp_const_sub (f:=fun q : ℝ=>q^s)]
    change (-1:ℝ)^2 • iteratedDeriv 2 (fun q : ℝ=>q^s) (1-p) = _
    rw [iteratedDeriv_pow]
    norm_num
  have hR := iteratedDeriv_fun_sum hD
  calc
    _ = iteratedDeriv 2 (fun q : ℝ=>∑ i∈range (s+1), bin s i*q^i) p := by
      rw [hR]
      apply sum_congr rfl
      intro i _
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
      ring
    _ = _ := by simp_rw [← bin_formula]; exact hL

/-- Complementing the two moment variables sends the differentiated
report vector to its reflected point, including the zero first orders. -/
theorem nullRadial_reversePowers (p x : ℝ) (s t : ℕ) :
    reversePowers (fun i j => (i.descFactorial 2:ℝ)*p^(i-2)*x^j) s t =
      (s.descFactorial 2:ℝ)*(1-p)^(s-2)*(1-x)^t := by
  rw [← radial_bin_derivative,bin_formula]
  unfold reversePowers
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end Response.SATSign
