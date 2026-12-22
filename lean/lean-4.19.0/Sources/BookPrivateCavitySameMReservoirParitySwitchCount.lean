module

public import BookPrivateCavitySameMReservoirRowExact
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

theorem exactRoster_shift_ratio (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (hAdm : Admissible Δ L A C) (hBare : ∀ k∈A,2≤(C k).card)
    (t s : ℕ) (z : ℝ) (hz : 0≤z)
    (hRat : ∀ i<s, 0<L.card-(t+i)*(1+3*Δ) ∧
      ((t+i+1:ℕ):ℝ)/((L.card-(t+i)*(1+3*Δ):ℕ):ℝ)≤z) :
    ((exactRoster L A C t).card:ℝ)≤z^s*((exactRoster L A C (t+s)).card:ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hi : s<s+1 := Nat.lt_succ_self _
    obtain ⟨hd,hr⟩ := hRat s hi
    have hOld := ih (fun i hi => hRat i (hi.trans (Nat.lt_succ_self _)))
    have h := (exactRoster_ratio_two_sided L A C Δ hAdm hBare (t+s)).1
    have hR : ((L.card-(t+s)*(1+3*Δ):ℕ):ℝ)*((exactRoster L A C (t+s)).card:ℝ)≤
        ((t+s+1:ℕ):ℝ)*((exactRoster L A C (t+s+1)).card:ℝ) := by exact_mod_cast h
    have hD : 0<((L.card-(t+s)*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast hd
    have hS : ((exactRoster L A C (t+s)).card:ℝ)≤z*((exactRoster L A C (t+s+1)).card:ℝ) := by
      calc
        _ ≤ (((t+s+1:ℕ):ℝ)*((exactRoster L A C (t+s+1)).card:ℝ))/
              ((L.card-(t+s)*(1+3*Δ):ℕ):ℝ) :=
          (le_div_iff₀ hD).mpr (by simpa [mul_comm] using hR)
        _ = (((t+s+1:ℕ):ℝ)/((L.card-(t+s)*(1+3*Δ):ℕ):ℝ))*((exactRoster L A C (t+s+1)).card:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
    refine hOld.trans ?_
    rw [show t+(s+1)=t+s+1 by omega,pow_succ]
    exact (mul_le_mul_of_nonneg_left hS (pow_nonneg hz _)).trans_eq (by ring)

theorem mask_keep_exp_lower (z : ℝ) (D : ℕ) (J : ℝ) (hz : 0≤z) (hz₄ : z≤1/4)
    (hJ : z*D≤J) : Real.exp (-2*J)≤(1-z)^D := by
  have hAbs : |-2*z|≤1 := by rw [abs_mul]; norm_num; rw [abs_of_nonneg hz]; linarith
  have hTan := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hAbs)).2
  have hx : Real.exp (-2*z)≤1-z := by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz₄)]
  calc
    _ ≤ Real.exp ((D:ℝ)*(-2*z)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-2*z)^D := Real.exp_natCast_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hx _

theorem exactRoster_shift_after_remove (L D : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ t s : ℕ) (z J : ℝ) (ht : 0<t) (hz : 0≤z) (hz₄ : z≤1/4)
    (hD : D⊆L) (hLoss : z*D.card≤J) (hAdm : Admissible Δ L A C)
    (hBare : ∀ k∈A,2≤(C k).card)
    (hRat : let H := L\D
      0<H.card-(t+s)*(1+3*Δ) ∧
      ((t+s+1:ℕ):ℝ)/((H.card-(t+s)*(1+3*Δ):ℕ):ℝ)≤z) :
    let H := L\D
    let A' := restrictConstraints A C H
    ((exactRoster L A C t).card:ℝ) ≤
      Real.exp (2*J)*z^s*((exactRoster H A' C (t+s)).card:ℝ) := by
  dsimp only at hRat ⊢
  let H := L\D
  let A' := restrictConstraints A C H
  obtain ⟨hPos,hRat⟩ := hRat
  have hrSmall (i : ℕ) (hi : i≤t+s) :
      0<H.card-i*(1+3*Δ) ∧ ((i+1:ℕ):ℝ)/((H.card-i*(1+3*Δ):ℕ):ℝ)≤z := by
    have hL : H.card-(t+s)*(1+3*Δ)≤H.card-i*(1+3*Δ) :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hi) _
    have hb : (0:ℝ)<((H.card-(t+s)*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast hPos
    have hc : ((H.card-(t+s)*(1+3*Δ):ℕ):ℝ)≤((H.card-i*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast hL
    have hI : ((i+1:ℕ):ℝ)≤((t+s+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right hi 1
    exact ⟨hPos.trans_le hL,(div_le_div₀ (by positivity) hI hb hc).trans hRat⟩
  have hA : Admissible Δ H A' C := admissible_restrict hAdm Finset.sdiff_subset
  have hB : ∀ k∈A',2≤(C k).card := fun k hk => hBare k (Finset.mem_filter.mp hk).1
  have hShift := exactRoster_shift_ratio H A' C Δ hA hB t s z hz (fun i hi => hrSmall (t+i) (by omega))
  have hDel : (1-z)^D.card*((exactRoster L A C t).card:ℝ)≤
      ((exactRoster H A' C t).card:ℝ) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    have hu₁ : t=u+1 := by omega
    have hu' := hrSmall u (by omega)
    rw [hu₁]
    exact exactRoster_many_remove_ratio L A C Δ hAdm hBare u z H.card hu'.1 hu'.2 (by linarith) D hD le_rfl
  have hStay := mask_keep_exp_lower z D.card J hz hz₄ hLoss
  have hCnt := (mul_le_mul_of_nonneg_right hStay (by positivity : 0≤((exactRoster L A C t).card:ℝ))).trans
    (hDel.trans hShift)
  have hExp := mul_le_mul_of_nonneg_left hCnt (Real.exp_pos (2*J)).le
  rw [← mul_assoc,←Real.exp_add,show 2*J+ -2*J=0 by ring,Real.exp_zero,one_mul] at hExp
  change _≤Real.exp (2*J)*_ *_
  simpa only [mul_assoc] using hExp

variable {V : Type*} [DecidableEq V]

def exactParityRoster (L : Finset E) (A : Finset K) (C : K→Finset E)
    (t : ℕ) (endpoint : E→Finset V) [Fintype V] (p : Finset V) : Finset (Finset E) :=
  (exactRoster L A C t).filter (fun S => incidenceBoundary endpoint S=p)

theorem exactParityRoster_restrict_mono (L H : Finset E) (A : Finset K) (C : K→Finset E)
    (t : ℕ) (endpoint : E→Finset V) [Fintype V] (p : Finset V) (hH : H⊆L) :
    exactParityRoster H (restrictConstraints A C H) C t endpoint p ⊆
      exactParityRoster L A C t endpoint p := by
  intro S hS
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hS
  obtain ⟨hsub,hc,ht⟩ := (exactRoster_mem _ _ _ _ _).mp hm
  have he : Compatible A C S := by
    intro k hk hn
    exact hc k (Finset.mem_filter.mpr ⟨hk,hn.trans hsub⟩) hn
  exact Finset.mem_filter.mpr ⟨(exactRoster_mem _ _ _ _ _).mpr ⟨hsub.trans hH,he,ht⟩,hp⟩

theorem restrictConstraints_twice {H L : Finset E} (A : Finset K) (C : K→Finset E)
    (hH : H⊆L) :
    restrictConstraints (restrictConstraints A C L) C H = restrictConstraints A C H := by
  ext k
  simp only [restrictConstraints,Finset.mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans hH⟩,h.2⟩⟩

theorem intersect_old_shift_ratio (L₀ L₁ : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ t s : ℕ) (z J : ℝ) (ht : 0<t) (hz : 0≤z) (hz₄ : z≤1/4)
    (hLoss : z*(L₀ \ L₁).card≤J)
    (hAdm : Admissible Δ L₀ (restrictConstraints A C L₀) C)
    (hBare : ∀ k∈restrictConstraints A C L₀,2≤(C k).card)
    (hRat : let H := L₀∩L₁
      0<H.card-(t+s)*(1+3*Δ) ∧
      ((t+s+1:ℕ):ℝ)/((H.card-(t+s)*(1+3*Δ):ℕ):ℝ)≤z) :
    let H := L₀∩L₁
    ((exactRoster L₀ (restrictConstraints A C L₀) C t).card:ℝ)≤
      Real.exp (2*J)*z^s*((exactRoster H (restrictConstraints A C H) C (t+s)).card:ℝ) := by
  have he : L₀ \ (L₀ \ L₁)=L₀∩L₁ := by
    ext e
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hh := exactRoster_shift_after_remove L₀ (L₀ \ L₁) (restrictConstraints A C L₀) C
    Δ t s z J ht hz hz₄ Finset.sdiff_subset hLoss hAdm hBare (by simpa only [he] using hRat)
  simpa only [he,restrictConstraints_twice A C Finset.inter_subset_left] using hh

theorem exact_parity_switch_count (L₀ L₁ : Finset E) (A : Finset K) (C : K→Finset E)
    [Fintype V] (endpoint : E→Finset V) (p₀ p₁ : Finset V)
    (Δ t s : ℕ) (z J c : ℝ) (ht : 0<t) (hz : 0≤z) (hz₄ : z≤1/4) (hc : 0<c)
    (hLoss : z*(L₀ \ L₁).card≤J)
    (hAdm : Admissible Δ L₀ (restrictConstraints A C L₀) C)
    (hBare : ∀ k∈restrictConstraints A C L₀,2≤(C k).card)
    (hRat : let H := L₀∩L₁
      0<H.card-(t+s)*(1+3*Δ) ∧
      ((t+s+1:ℕ):ℝ)/((H.card-(t+s)*(1+3*Δ):ℕ):ℝ)≤z)
    (hParity₀ : ((exactParityRoster L₀ (restrictConstraints A C L₀) C t endpoint p₀).card:ℝ)≤
      2*c*((exactRoster L₀ (restrictConstraints A C L₀) C t).card:ℝ))
    (hParity₁ : let H := L₀∩L₁
      c*((exactRoster H (restrictConstraints A C H) C (t+s)).card:ℝ)≤
        ((exactParityRoster H (restrictConstraints A C H) C (t+s) endpoint p₁).card:ℝ)) :
    ((exactParityRoster L₀ (restrictConstraints A C L₀) C t endpoint p₀).card:ℝ)≤
      (2*Real.exp (2*J))*z^s*((exactParityRoster L₁ (restrictConstraints A C L₁) C
        (t+s) endpoint p₁).card:ℝ) := by
  let H := L₀∩L₁
  have hCount := intersect_old_shift_ratio L₀ L₁ A C Δ t s z J ht hz hz₄ hLoss hAdm hBare hRat
  have hs := exactParityRoster_restrict_mono L₁ H (restrictConstraints A C L₁) C (t+s) endpoint p₁
    Finset.inter_subset_right
  rw [restrictConstraints_twice A C Finset.inter_subset_right] at hs
  have hm : ((exactParityRoster H (restrictConstraints A C H) C (t+s) endpoint p₁).card:ℝ)≤
      ((exactParityRoster L₁ (restrictConstraints A C L₁) C (t+s) endpoint p₁).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hs
  refine (hParity₀.trans (mul_le_mul_of_nonneg_left hCount (by positivity))).trans ?_
  have hf := mul_le_mul_of_nonneg_left (hParity₁.trans hm)
    (show 0≤(2*Real.exp (2*J))*z^s by positivity)
  convert hf using 1; ring

end JSP960.BookPrivateCavity.SameM.Reservoir

