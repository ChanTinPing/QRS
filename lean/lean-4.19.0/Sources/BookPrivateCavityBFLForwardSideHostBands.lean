module

public import BookPrivateCavityBFLForwardActualGuard
public import BookPrivateCavityBFLForwardSideStopTransfer
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

private theorem round_forward_band (v a : ℝ) (B : ℕ)
    (hv : 0≤v) (ha : 0≤a) (ha1 : a≤1) (hB : (B:ℝ) + 1≤a*v/2) :
    ∃ lo hi : ℕ,
      (∀ k : ℕ, (1-a/2)*v≤(k:ℝ) → (k:ℝ)≤(1+a/2)*v → lo≤k ∧ k≤hi) ∧
      (1-a)*v≤((lo-B:ℕ):ℝ) ∧ (hi:ℝ)≤(1+a)*v := by
  let lo := ⌊(1-a/2)*v⌋₊
  let hi := ⌈(1+a/2)*v⌉₊
  have hFl := Nat.lt_floor_add_one ((1-a/2)*v)
  have hCe := Nat.ceil_lt_add_one (show 0≤(1+a/2)*v by positivity)
  have hV : 0≤(1-a)*v := mul_nonneg (sub_nonneg.mpr ha1) hv
  have hR : (B:ℝ)≤lo := by dsimp [lo]; nlinarith only [hFl,hB,hV]
  have hRn : B≤lo := by exact_mod_cast hR
  refine ⟨lo,hi,?_,?_,?_⟩
  · intro k hk₁ hk₂
    constructor
    · exact_mod_cast (Nat.floor_le (show 0≤(1-a/2)*v by
        exact mul_nonneg (by linarith) hv)).trans hk₁
    · exact_mod_cast hk₂.trans (Nat.le_ceil ((1+a/2)*v))
  · rw [Nat.cast_sub hRn]
    dsimp [lo]
    nlinarith only [hFl,hB]
  · dsimp [hi]
    have hBn : (0:ℝ)≤B := by positivity
    nlinarith only [hCe,hB,hBn]

/-- Current graph's node/pair concentration provides exactly the integer
budgets including injectivity losses, with no independently postulated
roster bounds. -/
theorem actual_forward_host_bands {N : ℕ} (g : Graph)
    (hNodup : g.Nodup) (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (T : Finset Offer) (hT : ∀ t, t∈T ↔ faceVerts t⊆Finset.range N)
    (p a : ℝ) (hp : 0≤p) (ha : 0≤a) (ha1 : a≤1) (B : ℕ)
    (hLossD : (B:ℝ)+1≤a*((N:ℝ)*p)/2)
    (hLossC : (B:ℝ)+1≤a*((N:ℝ)*p^2)/2)
    (hD : ∀ u : Fin N, (1-a/2)*((N:ℝ)*p)≤(degree g u.val:ℝ) ∧
      (degree g u.val:ℝ)≤(1+a/2)*((N:ℝ)*p))
    (hC : ∀ u v : Fin N, u≠v →
      (1-a/2)*((N:ℝ)*p^2)≤((allPairWedges T g (canonicalEdge u.val v.val)).card:ℝ) ∧
      ((allPairWedges T g (canonicalEdge u.val v.val)).card:ℝ)≤(1+a/2)*((N:ℝ)*p^2)) :
    ∃ dLo dHi cLo cHi : ℕ, BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi ∧
      (1-a)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ) ∧ (1-a)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ) ∧
      (dHi:ℝ)≤(1+a)*((N:ℝ)*p) ∧ (cHi:ℝ)≤(1+a)*((N:ℝ)*p^2) := by
  obtain ⟨dl,du,hDb,hDl,hDu⟩ := round_forward_band ((N:ℝ)*p) a B (by positivity) ha ha1 hLossD
  obtain ⟨cl,cu,hCb,hCl,hCu⟩ := round_forward_band ((N:ℝ)*p^2) a B (by positivity) ha ha1 hLossC
  refine ⟨dl,du,cl,cu,bflHostBounds_of_actual_prefix g hNodup hg T hT ?_ ?_,hDl,hCl,hDu,hCu⟩
  · intro u
    exact hDb _ (hD u).1 (hD u).2
  · intro u v huv
    exact hCb _ (hC u v huv).1 (hC u v huv).2

open Filter in
/-- The bounded loss from used labels is absorbed on both degree scales
through the true polynomial thin cutoff. -/
theorem eventually_real_forward_loss (M B : ℕ) (hM : 3≤M)
    (eta : ℝ) (heta : eta<2/(M:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ,
      (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p → p≤1 →
      (B:ℝ)+1≤(N:ℝ)^(-eta)*((N:ℝ)*p)/2 ∧
      (B:ℝ)+1≤(N:ℝ)^(-eta)*((N:ℝ)*p^2)/2 := by
  have H := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr heta)).eventually_ge_atTop (2*((B:ℝ)+1)))
  filter_upwards [eventually_ge_atTop (1:ℕ),H] with N hN hn
  intro p hp hp1
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNp : (0:ℝ)<N := by linarith
  have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  let q := (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))
  have hq : 0<q := Real.rpow_pos_of_pos hNp _
  have hp0 : 0≤p := hq.le.trans hp
  have hEq : (N:ℝ)^(-eta)*((N:ℝ)*q^2)=(N:ℝ)^(2/(M:ℝ)-eta) := by
    unfold q
    rw [← Real.rpow_natCast,← Real.rpow_mul hNp.le]
    norm_num only [Nat.cast_ofNat]
    nth_rw 2 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hNp,← Real.rpow_add hNp]
    congr 1
    ring
  have hC : (B:ℝ)+1≤(N:ℝ)^(-eta)*((N:ℝ)*p^2)/2 := by
    refine (show (B:ℝ)+1≤(N:ℝ)^(-eta)*((N:ℝ)*q^2)/2 by rw [hEq]; linarith only [hn]).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq.le hp 2) (Nat.cast_nonneg _)) (Real.rpow_nonneg hNp.le _)) (by norm_num)
  refine ⟨hC.trans ?_,hC⟩
  have hP : p^2≤p := by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)) (Real.rpow_nonneg hNp.le _)) (by norm_num)

end JSP960.BookPrivateCavity

