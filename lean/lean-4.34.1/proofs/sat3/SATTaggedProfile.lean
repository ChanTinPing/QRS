module

public import SATTaggedPath
public import SATTaggedOrigin
public import SATTaggedDust
@[expose] public section

/-! The finite certificate only verifies a single fixed template.
No posterior, interval or optimizer is an input to the verifier. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset MeasureTheory
open Response.SAT

structure Profile where
  N : Nat
  S : Nat
  Q : Nat
  D : Nat
  b : Nat
  L : Nat
  M : Nat
  m : Nat
  H : Nat
  r : Nat
  t : Nat
  U : List Nat
  V : List Nat
  K : List Nat
  A : List Nat
  B : List Nat
  C : List Nat
  first : Knot
  rest : List Knot
  cols : Row

def Profile.core (p : Profile) :=
  bundle p.S p.D p.Q p.r p.U p.V p.K p.A p.B p.C

def Profile.valid (p : Profile) : Bool :=
  decide (0 < p.N ∧ 0 < p.S ∧ 0 < p.Q ∧ p.U.length = p.V.length ∧
    p.A.length = p.r ∧ p.B.length = p.r ∧ p.C.length = p.r ∧
    p.A.sum ≤ p.L ∧ p.B.sum ≤ p.L ∧ p.C.sum ≤ p.L ∧
    p.D*(p.A.sum*p.S+p.B.sum*p.K.sum) ≤ p.M*p.Q*p.S ∧
    p.D*fractionSum 2 p.B ≤ p.Q*p.m) &&
  (List.range p.r).all (fun i => decide (p.C.getD i 0 ≤ p.A.getD i 0)) &&
  origin p.S p.N p.first.i p.U p.V &&
  (p.first::p.rest).all (Knot.bounds p.N p.H) &&
  path p.N p.S p.m p.t p.U p.K p.first p.rest

def Profile.guarded (p : Profile) :=
  (p.first::p.rest).all (fun x =>
    x.test p.N p.S p.Q p.D p.b p.L p.M p.cols p.U p.V p.K)

theorem Profile.cont (p : Profile) : Continuous (Function.uncurry p.core) := by
  have ev (L : List Nat) : Continuous (fun x : ℝ => evalAt x L) := by
    induction L with
    | nil => simp only [evalAt];exact continuous_const
    | cons a L ih => simp only [evalAt]; exact continuous_const.add (continuous_id.mul ih)
  have he : Continuous (fun x : ℝ×ℝ => 1-x.1) := by fun_prop
  unfold Function.uncurry core bundle envelope signed KernelVal nodeWeight
  have h₁ := (ev p.U).comp he
  have h₂ := (ev p.V).comp he
  have h₃ := (ev (0::p.K)).comp he
  unfold Function.comp at *
  fun_prop

set_option maxHeartbeats 1500000 in
theorem profile_sound (p : Profile) (ht : p.valid = true)
    (hA : p.cols = assembled p.A p.B p.C p.N p.b)
    (hg : p.guarded = true)
    {Γ : ChannelLaw} (hc : Calibrated Response.SATModel.Boundary.prior Γ) :
    (∫ u : Input, Frame.dust u ∂MidCut.law Γ) ≤
      (∫ u : Input, p.core u.1.val (Real.sqrt u.2.val) ∂MidCut.law Γ) + (p.t:ℝ)/p.S := by
  simp only [Profile.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨⟨⟨⟨⟨hN,hS,hQ,hUV,hAL,hBL,hCL,ha,hb,hcL,hM,hm⟩,hAC⟩,ho⟩,hd⟩,hp⟩ := ht
  have hf := flow hAL hBL hCL hQ hS hAC hM
  refine dust_price hc p.cont (D:=(p.H:ℝ)/p.S) (c:=p.first.xx p.N) (by positivity) ?_ ?_
  · intro x hx hx₀ y hy
    have h₁ := hd p.first (by simp)
    change Knot.bounds _ _ _ = true at h₁
    simp only [Knot.bounds,decide_eq_true_eq] at h₁
    have h := origin_sound hS hN h₁.2.1 ho hx hx₀
    have hf' := (hf (1-x^2) ⟨sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2),
      sub_le_self _ (sq_nonneg x)⟩).1
    refine le_trans (le_trans h (le_add_of_nonneg_right ?_)) (le_add_of_nonneg_right (by positivity))
    refine sum_nonneg fun i hi => mul_nonneg (hf' i hi) ?_
    exact (bound_cell _ hy).1
  · intro x hx hx₀
    have hs : ∀ k ∈ p.first::p.rest, covered p.core p.N p.S k := by
      intro k hk w hw
      exact knot_sound hN hS hQ ha hb hcL hAL hBL hCL hA
        (List.all_eq_true.mp hg k hk) hf hw
    simpa only [neg_div,Profile.core] using path_sound hN hS hQ hUV hBL hm hp hd hs hx hx₀

#print axioms profile_sound
end Response.SATSign.Tagged.Packing
