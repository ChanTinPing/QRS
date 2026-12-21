module

public import ZigzagForcedQuadratic
public import ZigzagMarkedOffDiagonal
public import ZigzagMarkPerturbation
@[expose] public section

/-! The two remaining random corrections under the actual tilted
top-class mark law. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x b : ℕ}

def highLocalField (A : Finset (Finset (Fin x))) (b : ℕ) (β s : ℝ) (v : Fin x) (a : Bool × Bool) : ℝ :=
  localMark (4*b) (s-β*vertexOccupancy A v) s a

def highTiltedMarkMass (A : Finset (Finset (Fin x))) (b : ℕ) (β s : ℝ) (bits : Fin x → Bool × Bool) : ℝ :=
  markProductMass (fun v => markTilt (pairMarkMass (4*b)) (highLocalField A b β s v)) bits

def highMarkResidual (A : Finset (Finset (Fin x))) (b : ℕ) (β ρ : ℝ) (bits : Fin x → Bool × Bool) : ℝ :=
  forcedQuadratic A (4*b) β bits +
    ρ*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) bits +
    β^2*(A.card:ℝ)*((b:ℝ)+1)

theorem highLocalField_abs_le (A : Finset (Finset (Fin x))) (hb : 0 < b)
    (cap : ∀ v, vertexOccupancy A v ≤ 2) {β s : ℝ} (sn : 0 ≤ s) (sb : s ≤ β)
    (v : Fin x) (a : Bool × Bool) : |highLocalField A b β s v a| ≤ 32*β*(b:ℝ)^2 := by
  have βn := sn.trans sb
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have r : 1 ≤ (4:ℝ)*b := by linarith
  have cnt : (vertexOccupancy A v:ℝ) ≤ 2 := by exact_mod_cast cap v
  have hbnd : |s-β*vertexOccupancy A v| ≤ 2*β := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left cnt βn,sn]
    · nlinarith only [mul_nonneg βn (Nat.cast_nonneg (vertexOccupancy A v)),sb,βn]
  refine (localMark_abs_le r _ _ _).trans ?_
  rw [abs_of_nonneg sn]
  calc
    _ ≤ 2*(2*β)*(4*b)+β*(4*(b:ℝ))^2 :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right sb (sq_nonneg _))
    _ ≤ _ := by
      nlinarith only [mul_nonneg (mul_nonneg βn (Nat.cast_nonneg (α:=ℝ) b)) (sub_nonneg.mpr hb')]

set_option maxHeartbeats 1200000 in
theorem highMarkResidual_error (A : Finset (Finset (Fin x))) (hx : 0 < x) (hb : 0 < b)
    (size : ∀ U ∈ A, U.card = b) (cap : ∀ v, vertexOccupancy A v ≤ 2)
    {β s ρ : ℝ} (sn : 0 ≤ s) (sb : s ≤ β) (ρn : 0 ≤ ρ)
    (small : exp 1*(4*ρ)*((x:ℝ)*(8*b)^2) < 1) :
    let r := (4:ℝ)*b
    let B := 32*β*(b:ℝ)^2
    let k := 8*β^2*r*(1+b*r)
    let δ := x*k*(exp (2*B)-1)
    let σ := x*k^2
    let d := x*r*(exp (2*B)-1)
    let z := exp 1*(4*ρ)*(x*(2*r)^2)
    let E := exp (2*ρ*(x*r^2+2*d^2))*(1+2*z/(1-z))-1
    |markMean (highTiltedMarkMass A b β s) (fun a => exp (highMarkResidual A b β ρ a))-1| ≤
      δ+(exp (2*δ+2*σ)-1)+E := by
  intro r B k δ σ d z E
  let μ (_ : Fin x) := pairMarkMass r
  let L := highLocalField A b β s
  let ν (v : Fin x) := markTilt (μ v) (L v)
  let f := forcedQuadratic A r β
  let g (a : Fin x → Bool × Bool) := ρ*offDiagonalMark (fun _ => markSide r true) (fun _ => markSide r false) a
  let m := -β^2*(A.card:ℝ)*((b:ℝ)+1)
  have rp : 0 < r := by unfold r; positivity
  have r1 : 1 ≤ r := by unfold r; linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]
  have Bn : 0 ≤ B := by unfold B; positivity [sn.trans sb]
  have kn : 0 ≤ k := by unfold k; positivity
  have μn (v : Fin x) (a : Bool × Bool) : 0 ≤ μ v a := (pairMarkMass_pos rp a).le
  have μt (v : Fin x) : ∑ a, μ v a = 1 := pairMarkMass_total _
  have νn (v : Fin x) (a : Bool × Bool) : 0 ≤ ν v a := markTilt_nonneg (μ v) (L v) (μn v) (μt v) a
  have νt (v : Fin x) : ∑ a, ν v a = 1 := markTilt_total (μ v) (L v) (μn v) (μt v)
  have D (i : Fin x) (a c : Fin x → Bool × Bool) (he : ∀ j, j ≠ i → a j = c j) : |f a-f c| ≤ k :=
    forcedQuadratic_variation A r1 β size cap i a c he
  have Hb (v : Fin x) (a : Bool × Bool) : |L v a| ≤ B := highLocalField_abs_le A hb cap sn sb v a
  have shift := markProduct_tilt_variation μ L f μn μt (fun _ => k) D Hb
  have μmean : markMean (markProductMass μ) f = m := forcedQuadratic_mean A rp β size
  rw [μmean,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at shift
  have ee := markMean_bounded_differences ν f νn νt (fun _ => k) (fun _ => kn) D 2
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at ee
  have Q : markMean (markProductMass ν) (fun a => exp (2*(f a-markMean (markProductMass ν) f))) ≤ exp (2*σ) := by
    refine ee.trans_eq ?_
    unfold σ
    congr 1
    ring
  have off := tiltedMark_offDiagonal_le μ L (fun _ => markSide r true) (fun _ => markSide r false) μn μt
    (fun _ => markSide_centered rp _) (fun _ => markSide_centered rp _) Bn rp
    (show 0 ≤ 2*ρ by positivity) (show 0 < Fintype.card (Fin x) by simpa only [Fintype.card_fin] using hx)
    Hb (fun _ => markSide_abs_le r1 true) (fun _ => markSide_abs_le r1 false)
    (by simpa only [Fintype.card_fin,show 2*(2*ρ)=4*ρ by ring,show 2*r=8*b by unfold r; ring] using small)
  have O : markMean (markProductMass ν) (fun a => exp (2*|g a|)) ≤ 1+E := by
    simp only [Fintype.card_fin] at off
    have e (a : Fin x → Bool × Bool) : exp (2*|g a|) =
        exp (2*ρ*|offDiagonalMark (fun _ => markSide r true) (fun _ => markSide r false) a|) := by
      unfold g
      rw [abs_mul,abs_of_nonneg ρn,mul_assoc]
    simp_rw [e]
    have h' : markMean (markProductMass ν)
        (fun a => exp (2*ρ*|offDiagonalMark (fun _ => markSide r true) (fun _ => markSide r false) a|)) ≤
        exp (2*ρ*((x:ℝ)*r^2+2*d^2))*(1+2*z/(1-z)) := by
      convert off using 1
      · exact markMean_fintype_irrel _ _ _ _
      · simp only [d,z,show 2*(2*ρ)=4*ρ by ring]
    refine h'.trans_eq ?_
    unfold E
    ring
  have δn : 0 ≤ δ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) kn)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))
  have full : (∑ a : Fin x → Bool × Bool, markProductMass ν a) = 1 := by
    convert markProductMass_total ν νt using 1
    exact sum_congr (by ext a; simp only [mem_univ]) (fun _ _ => rfl)
  have h := markPerturbation_error (markProductMass ν) f g
    (fun a => prod_nonneg fun v _ => νn v (a v)) full δn
    (show 0 ≤ σ by unfold σ; positivity) shift Q O
  have eq (a : Fin x → Bool × Bool) : f a+g a-m = highMarkResidual A b β ρ a := by
    unfold highMarkResidual m f g r
    ring
  simp_rw [eq] at h
  convert h using 1
  exact congrArg (fun q : ℝ => |q-1|) (markMean_fintype_irrel _ _ _ _)

end Response.Zigzag.Replica.FibreRepair
