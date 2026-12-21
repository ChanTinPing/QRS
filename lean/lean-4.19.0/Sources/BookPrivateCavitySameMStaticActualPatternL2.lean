module


public import BookPrivateCavitySameMStaticPositiveActualOverlap
public import BookPrivateCavitySameMStaticDualMomentEndpoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

set_option maxHeartbeats 550000 in
theorem actualPositivePath_moment_from_relatives
    (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) (hMass : ∑ ω,P ω=1)
    (L : ℕ) (hL : 0<L) (hV : L+3≤Fintype.card V)
    (b η C : ℝ) (hb : 0≤b) (hη : 0≤η) (hη' : η≤1) (hC : 0≤C)
    (hOne : ∀ f : PositivePathVertex L↪V, (1-η)*(b^(2*L+1)*(Fintype.card V:ℝ)^(-(2*L+1:ℕ)/2:ℝ))
      ≤weightedTest P (fun ω=>positivePathEmbeddingBool (A ω) L f))
    (hTwo : ∀ f g : PositivePathVertex L↪V,¬(exactPositiveOverlapChart f g).1.Nonempty →
      weightedTest P (fun ω=>positivePathEmbeddingBool (A ω) L f && positivePathEmbeddingBool (A ω) L g)≤
        (1+η)*(b^(2*L+1)*(Fintype.card V:ℝ)^(-(2*L+1:ℕ)/2:ℝ))^2)
    (hT4 : ∀ H : Finset (V×V),H.card≤(2*L+1)*2 →
      (∃ rank : V→ℕ,∀ e∈H,rank e.1<rank e.2) → (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
      weightedTest P (fun x=>positiveHostHit (A x) H)≤C*(1/Real.sqrt (Fintype.card V))^H.card) :
    let n : ℝ := Fintype.card V
    let U := PositivePathVertex L
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>((Fintype.card (staticLabelledAlternatingPath (A x) L):ℝ)/n^(5/2:ℝ)-b^(2*L+1))^2) ≤
      (b^(2*L+1))^2*(3*η+2*((L:ℝ)+3)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  let U := PositivePathVertex L
  let e := 2*L+1
  let ok := fun (f : U↪V) (x : Ω)=>positivePathEmbeddingBool (A x) L f
  have hU : Fintype.card U=L+3 := by simp [U,Fintype.card_sum]; omega
  have hV₀ : 0<Fintype.card V := by omega
  have hUV : Fintype.card U≤Fintype.card V := by simpa [hU] using hV
  have hB : 1/Real.sqrt (Fintype.card V)≤1 := by
    apply (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hV₀))).mpr
    exact (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt (by exact_mod_cast hV₀))
  have hScale : (Fintype.card U:ℝ)=(e:ℝ)/2+5/2 := by rw [hU]; dsimp [e]; push_cast; ring
  have h := positiveFixedTemplate_L2_from_relative_queries P hP hMass ok e 0 (by decide) hV₀ hUV hScale
    (by rw [hU]; dsimp [e]; omega) b η C hb hη hη' hC hOne hTwo ?_
  · have heq (x : Ω) : literalPositiveCount ok x=(Fintype.card (staticLabelledAlternatingPath (A x) L):ℝ) :=
      literalPositivePath_count (A x) L
    simp only [heq,hU,Nat.cast_add,Nat.cast_ofNat] at h
    exact h
  · intro c p hc
    apply weightedPositivePath_pair_overlap A hSym P hP c p hc
    intro H hLo hHi rank deg
    refine (hT4 H hHi rank deg).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply pow_le_pow_of_le_one (by positivity) hB
    dsimp [e]
    omega

set_option maxHeartbeats 550000 in
theorem actualPositiveChord_moment_from_relatives
    (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) (hMass : ∑ ω,P ω=1)
    (L : ℕ) (hL : 0<L) (hV : L+4≤Fintype.card V)
    (b η C : ℝ) (hb : 0≤b) (hη : 0≤η) (hη' : η≤1) (hC : 0≤C)
    (hOne : ∀ f : PositiveChordVertex L↪V, (1-η)*(b^(2*L+3)*(Fintype.card V:ℝ)^(-(2*L+3:ℕ)/2:ℝ))
      ≤weightedTest P (fun ω=>positiveChordEmbeddingBool (A ω) L f))
    (hTwo : ∀ f g : PositiveChordVertex L↪V,¬(exactPositiveOverlapChart f g).1.Nonempty →
      weightedTest P (fun ω=>positiveChordEmbeddingBool (A ω) L f && positiveChordEmbeddingBool (A ω) L g)≤
        (1+η)*(b^(2*L+3)*(Fintype.card V:ℝ)^(-(2*L+3:ℕ)/2:ℝ))^2)
    (hT4 : ∀ H : Finset (V×V),H.card≤(2*L+3)*2 →
      (∃ rank : V→ℕ,∀ e∈H,rank e.1<rank e.2) → (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
      weightedTest P (fun x=>positiveHostHit (A x) H)≤C*(1/Real.sqrt (Fintype.card V))^H.card) :
    let n : ℝ := Fintype.card V
    let U := PositiveChordVertex L
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>((Fintype.card (staticLabelledAlternatingFreshChord (A x) L):ℝ)/n^(5/2:ℝ)-b^(2*L+3))^2) ≤
      (b^(2*L+3))^2*(3*η+2*((L:ℝ)+4)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  let U := PositiveChordVertex L
  let e := 2*L+3
  let ok := fun (f : U↪V) (x : Ω)=>positiveChordEmbeddingBool (A x) L f
  have hU : Fintype.card U=L+4 := by simp [U,PositiveChordVertex,PositivePathVertex,Fintype.card_sum]; omega
  have hV₀ : 0<Fintype.card V := by omega
  have hUV : Fintype.card U≤Fintype.card V := by simpa [hU] using hV
  have hB : 1/Real.sqrt (Fintype.card V)≤1 := by
    apply (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hV₀))).mpr
    exact (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt (by exact_mod_cast hV₀))
  have hScale : (Fintype.card U:ℝ)=(e:ℝ)/2+5/2 := by rw [hU]; dsimp [e]; push_cast; ring
  have h := positiveFixedTemplate_L2_from_relative_queries P hP hMass ok e 1 le_rfl hV₀ hUV hScale
    (by rw [hU]; dsimp [e]; omega) b η C hb hη hη' hC hOne hTwo ?_
  · have heq (x : Ω) : literalPositiveCount ok x=(Fintype.card (staticLabelledAlternatingFreshChord (A x) L):ℝ) :=
      literalPositiveChord_count (A x) L
    simp only [heq,hU,Nat.cast_add,Nat.cast_ofNat] at h
    exact h
  · intro c p hc
    apply weightedPositiveChord_pair_overlap A hSym P hP hL c p hc
    intro H hLo hHi rank deg
    refine (hT4 H hHi rank deg).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply pow_le_pow_of_le_one (by positivity) hB
    dsimp [e]
    omega

end JSP960.BookPrivateCavity.SameM

