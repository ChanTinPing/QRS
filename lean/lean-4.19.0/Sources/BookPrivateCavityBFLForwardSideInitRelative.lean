module

public import BookPrivateCavityBFLForwardSideInitCount
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem sideComplete_initial_relative {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N) (hR : Set.InjOn root I)
    (g : Graph) (hC : ∀ e : Edge,e.1<e.2 → e.2<N → e∈g)
    (hN : 0<N) (hSmall : I.card+(j+1) ≤ N) :
    |rootedExtCount (sideFullRoster F I root) (sideImageTests F root) g/(N:ℝ)^(j+1)-1| ≤
      ((j+1:ℕ):ℝ)*((I.card+(j+1):ℕ):ℝ)/(N:ℝ) := by
  rw [sideFullRoster_complete_count F I hI root hR g hC]
  let k := j+1
  let q := I.card+k
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hpw : (0:ℝ)<(N:ℝ)^k := pow_pos hN0 _
  have hQ : q≤N := hSmall
  have hL : (N-q)^k ≤ (N-I.card).descFactorial k := by
    refine le_trans (Nat.pow_le_pow_left (by dsimp [q]; omega) _) (Nat.pow_sub_le_descFactorial _ _)
  have hU := (Nat.descFactorial_le_pow (N-I.card) k).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hl : ((N-q:ℕ):ℝ)^k ≤ ((N-I.card).descFactorial k:ℝ) := by exact_mod_cast hL
  have hu : ((N-I.card).descFactorial k:ℝ) ≤ (N:ℝ)^k := by exact_mod_cast hU
  have hNorm : ((N-q:ℕ):ℝ)/(N:ℝ)=1-(q:ℝ)/(N:ℝ) := by
    rw [Nat.cast_sub hQ,sub_div,div_self hN0.ne']
  have hB : (-2:ℝ) ≤ -(q:ℝ)/(N:ℝ) := by
    have hq : (q:ℝ) ≤ N := by exact_mod_cast hQ
    have hh := (div_le_iff₀ hN0).mpr (show (q:ℝ) ≤ (1:ℝ)*N by simpa using hq)
    rw [neg_div]
    linarith only [hh]
  have hb := one_add_mul_le_pow hB k
  rw [show (1:ℝ)+k*(-(q:ℝ)/(N:ℝ)) = 1-((k:ℝ)*q)/(N:ℝ) by ring,
    show (1:ℝ)+(-(q:ℝ)/(N:ℝ)) = 1-(q:ℝ)/(N:ℝ) by ring,
    ← hNorm,div_pow] at hb
  have hLow := hb.trans (div_le_div_of_nonneg_right hl hpw.le)
  have hUp := div_le_one_of_le₀ hu hpw.le
  change |((N-I.card).descFactorial k:ℝ)/(N:ℝ)^k-1| ≤ (k:ℝ)*(q:ℝ)/(N:ℝ)
  have hW : 0 ≤ (k:ℝ)*(q:ℝ)/(N:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith only [hLow],by linarith only [hUp,hW]⟩

end JSP960.BookPrivateCavity

