module

public import ZigzagPositiveProfile
public import ZigzagMenuMass
@[expose] public section

/-! An integral residual class histogram. The last two coordinates
absorb the two rounding errors, preserving both constraints exactly. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt

structure Shape (b x k : ℕ) (y : ℝ) (f : ℕ → ℕ) : Prop where
  classes : ∑ i ∈ Ico 1 b, f i = k
  sites : ∑ i ∈ Ico 1 b, i*f i = x
  small : ∀ i ∈ Ico 1 (b-2), (f i:ℝ) ≤ k*p b y i ∧ k*p b y i < f i + 1
  second : k*p b y (b-2) ≤ f (b-2) ∧ (f (b-2):ℝ) ≤ k*p b y (b-2)+(b:ℝ)^2
  top : k*p b y (b-1) - (b:ℝ)^2 ≤ f (b-1) ∧ (f (b-1):ℝ) ≤ k*p b y (b-1)

theorem last_two {M : Type} [AddCommMonoid M] {b : ℕ} (hb : 3 ≤ b) (f : ℕ → M) :
    ∑ i ∈ Ico 1 b, f i =
      (∑ i : ↥(Ico 1 (b-2)), f i.val) + f (b-2) + f (b-1) := by
  have h := sum_attach (Ico 1 (b-2)) f
  change (∑ i : ↥(Ico 1 (b-2)), f i.val) = _ at h
  rw [h]
  conv_lhs => rw [show b = b-1+1 by omega,sum_Ico_succ_top (by omega : 1 ≤ b-1)]
  congr 1
  conv_lhs => rw [show b-1 = b-2+1 by omega,sum_Ico_succ_top (by omega : 1 ≤ b-2)]

variable {b k x : ℕ} {y : ℝ}

theorem round (hb : 50 ≤ b) (hk : 0 < k) (hy : critical b x k y)
    (ht : (b:ℝ)^2 ≤ k*p b y (b-1)) : ∃ f, Shape b x k y f := by
  let S := Ico 1 (b-2)
  let a (i : ℕ) := k*p b y i
  have h3 : 3 ≤ b := by omega
  have h2 : 2 ≤ b := by omega
  have hn (i : ℕ) : 0 < a i := mul_pos (by positivity) (p_pos h2 y i)
  have hK : ∑ i ∈ Ico 1 b, a i = k := by
    unfold a
    rw [← mul_sum,Tilt.total h2,mul_one]
  have hX : ∑ i ∈ Ico 1 b, (i:ℝ)*a i = x := by
    unfold a
    simp_rw [mul_left_comm _ (k:ℝ)]
    rw [← mul_sum,hy,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  rw [last_two h3] at hK hX
  have hs : ((b-1:ℕ):ℝ) * Fintype.card S ≤ (b:ℝ)^2 := by
    rw [sq]
    apply mul_le_mul (by exact_mod_cast Nat.sub_le b 1) _ (by positivity) (by positivity)
    simp only [S,Fintype.card_coe,Nat.card_Ico,Nat.cast_le]
    omega
  obtain ⟨u,v,hu,hv,htK,htX,hu₁,hv₁,hu₂,hv₂⟩ :=
    Restore.round_two_adjacent (I:=↥S) (b-1:ℕ) k x (fun i => i.val) (fun i => a i.val)
      (a (b-2)) (a (b-1)) (by omega)
      (by intro i; have := mem_Ico.mp i.property;omega) (hn _).le
      (by simpa only [Int.cast_natCast] using hs.trans ht)
      (by simpa only [Int.cast_natCast] using hK)
      (by rw [show ((b-1:ℕ):ℤ)-1 = ((b-2:ℕ):ℤ) by omega]
          simpa only [Int.cast_natCast] using hX)
  let f (i : ℕ) := if i = b-1 then v.toNat else if i = b-2 then u.toNat else ⌊a i⌋₊
  have hf (i : ↥S) : (f i.val:ℤ) = ⌊a i.val⌋ := by
    have hi := (mem_Ico.mp i.property).2
    simp only [f,ite_eq_right (by omega : i.val ≠ b-1),ite_eq_right (by omega : i.val ≠ b-2)]
    exact Int.natCast_floor_eq_floor (hn _).le
  have hU : (f (b-2):ℤ) = u := by simp [f,show b-2 ≠ b-1 by omega,hu]
  have hV : (f (b-1):ℤ) = v := by simp [f,hv]
  have hU' : (f (b-2):ℝ) = u := by exact_mod_cast hU
  have hV' : (f (b-1):ℝ) = v := by exact_mod_cast hV
  simp only [Int.cast_natCast] at hu₂ hv₂
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · rw [last_two h3]
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_sum,hf,hU,hV]
    exact htK
  · rw [last_two h3]
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,hf,hU,hV]
    rw [show ((b-2:ℕ):ℤ) = ((b-1:ℕ):ℤ)-1 by omega]
    exact htX
  · intro i hi
    have := (mem_Ico.mp hi).2
    simp only [f,ite_eq_right (by omega : i ≠ b-1),ite_eq_right (by omega : i ≠ b-2)]
    exact ⟨Nat.floor_le (hn _).le,Nat.lt_floor_add_one _⟩
  · rw [hU']
    exact ⟨hu₁,hu₂.trans (by exact add_le_add_right hs _)⟩
  rw [hV']
  exact ⟨(sub_le_sub_left hs _).trans hv₂,hv₁⟩

#print axioms round
end Response.Zigzag.Replica.Profile
