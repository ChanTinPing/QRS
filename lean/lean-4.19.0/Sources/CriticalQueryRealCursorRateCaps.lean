module

public import CriticalQueryPhysicalCursorDrive
@[expose] public section

/-! Explicit finite-time retention-rate bounds using the exact remaining
quota and exposed-population count of the original fixed-size sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section

theorem retention_rate_from_population_change (N U r k H Vsc K W P : ℝ)
    (hH : 0<H) (hU : H≤U) (hUN : U≤N) (hr : 0≤r) (hkr : k≤r)
    (hDiff : r-k≤K+W) (hExp : N-U≤Vsc) :
    k/U≤r/H ∧ |k/U-P|≤|r/N-P|+(K+W+(r/N)*Vsc)/H := by
  have hU0 := hH.trans_le hU
  have hN0 := hU0.trans_le hUN
  have hQ : k/U≤r/H := (div_le_div_of_nonneg_right hkr hU0.le).trans
    (div_le_div_of_nonneg_left hr hH hU)
  have he : k/U-P=(r/N-P)+(k-r)/U+(r/N)*(N-U)/U := by
    field_simp
    ring
  have hD : |k/U-P|≤|r/N-P|+((r-k)+(r/N)*(N-U))/U := by
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_eq ?_
    have hV : 0≤(r/N)*(N-U)/U :=
      div_nonneg (mul_nonneg (div_nonneg hr hN0.le) (sub_nonneg.mpr hUN)) hU0.le
    rw [abs_of_nonneg hV,abs_div,abs_of_pos hU0,abs_of_nonpos (sub_nonpos.mpr hkr),neg_sub,add_div]
    ring
  have ht : 0≤K+W+(r/N)*Vsc := by
    have hw : 0≤K+W := (sub_nonneg.mpr hkr).trans hDiff
    have he : 0≤Vsc := (sub_nonneg.mpr hUN).trans hExp
    positivity
  refine ⟨hQ,hD.trans (add_le_add_right ?_ _)⟩
  exact (div_le_div_of_nonneg_right
    (add_le_add hDiff (mul_le_mul_of_nonneg_left hExp (div_nonneg hr hN0.le))) hU0.le).trans
      (div_le_div_of_nonneg_left ht hH hU)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem real_cursor_rate_caps (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : ℕ} (C : TrueChronology G univ S K)
    (T : CanonicalCursor V) (i : Fin K) (hSame : C.state i.val=T.state)
    (hQuota : T.quota=(S∩T.state.unseen).card) (W D : ℕ)
    (hW : (active T.state.queue).length≤W)
    (hD : ∀ x,(hostHits G x univ).card≤D)
    (h : K*(D+1)<Fintype.card V) (P : ℝ) :
    let N := (Fintype.card V:ℝ)
    let E := (K:ℝ)*((D:ℝ)+1)
    let H := N-E
    let r := (S.card:ℝ)
    let q := (T.quota:ℝ)/T.state.unseen.card
    q≤r/H ∧ |q-P|≤|r/N-P|+((K:ℝ)+(W:ℝ)+(r/N)*E)/H := by
  dsimp only
  let N : ℝ := Fintype.card V
  let E : ℝ := (K:ℝ)*((D:ℝ)+1)
  let H : ℝ := N-E
  have hR : H>0 := by
    dsimp [H,N,E]
    exact sub_pos.mpr (by exact_mod_cast h)
  have hSeen := C.true_coarse_live_rates (subset_univ _) i.val i.isLt.le W D (hSame ▸ hW)
    (fun x _=>hD x)
  rw [hSame,←hQuota,card_univ] at hSeen
  have hPop : Fintype.card V ≤ T.state.unseen.card+K*(D+1) := by
    have hi := Nat.mul_le_mul_right (D+1) i.isLt.le
    omega
  have hCap : H≤(T.state.unseen.card:ℝ) := by
    dsimp [H,N,E]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hPop
  have hLost : (S.card:ℝ)-(T.quota:ℝ)≤(K:ℝ)+W := by
    apply sub_le_iff_le_add.mpr
    have hJ : S.card≤K+W+T.quota := by omega
    exact_mod_cast hJ
  have hBound : (T.state.unseen.card:ℝ)≤N := by
    have hU : T.state.unseen.card≤Fintype.card V := Finset.card_le_univ _
    dsimp [N]
    exact_mod_cast hU
  have hExp : N-(T.state.unseen.card:ℝ)≤E := by linarith [show N-E≤(T.state.unseen.card:ℝ) from hCap]
  exact retention_rate_from_population_change N _ _ _ H E K W P hR hCap hBound
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hSeen.2.2) hLost hExp

#print axioms real_cursor_rate_caps
end
end JSP960.CriticalQuery.FixedSample
