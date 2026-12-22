module

public import CriticalQueryTrueResidualForestActualHoleAdaptive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The genuine fixed-size law may be split by its exact forbidden-hit
set without a union bound over hit sets. This inequality keeps the
conditional slice weights, and handles infeasible hit sets explicitly. -/
theorem forest_slice_batch_mixture_bound (R B : Finset V) (hBR : B⊆R) (k : ℕ) (hk : k≤R.card)
    (f : Finset V→Finset V→ℝ) (ε : ℝ)
    (hf : ∀ H⊆B,H.card≤k → k-H.card≤(R\B).card →
      sliceMean (R\B) (k-H.card) (f H)≤ε) :
    sliceMean R k (fun S=>f (S∩B) (S\B))≤ε := by
  classical
  have hPoint (g : Finset V→Finset V→ℝ) (S : Finset V) :
      g (S∩B) (S\B)=∑ H∈B.powerset, if S∩B=H then g H (S\B) else 0 := by
    symm
    rw [sum_eq_single (S∩B)]
    · simp
    · intro H _ h
      rw [ite_eq_right (Ne.symm h)]
    · intro h
      exact (h (mem_powerset.mpr inter_subset_right)).elim
  have hNorm (S : Finset V) :
      (1:ℝ)=∑ H∈B.powerset, if S∩B=H then 1 else 0 := by
    exact hPoint (fun _ _=>1) S
  have hEach (H : Finset V) (hH : H∈B.powerset) :
      sliceMean R k (fun S=>if S∩B=H then f H (S\B) else 0)≤
      ε*sliceMean R k (fun S=>if S∩B=H then 1 else 0) := by
    by_cases hGate : H.card≤k ∧ k-H.card≤(R\B).card
    · have ha := sliceMean_batch R B H k hBR (mem_powerset.mp hH) hGate.1 hk hGate.2 (f H)
      have hb := sliceMean_batch R B H k hBR (mem_powerset.mp hH) hGate.1 hk hGate.2 (fun _=>1)
      rw [ha,hb,sliceMean_const _ _ hGate.2 1,mul_one,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hf H (mem_powerset.mp hH) hGate.1 hGate.2) (by positivity)
    · have hEmpty (S : Finset V) (hS : S∈R.powersetCard k) : S∩B≠H := by
        intro he
        have hkS := (mem_powersetCard.mp hS).2
        have hh := card_le_card (inter_subset_left : S∩B⊆S)
        have hBB := card_le_card (sdiff_subset_sdiff (mem_powersetCard.mp hS).1 (Subset.rfl : B⊆B))
        have hAdd : (S\B).card+(S∩B).card=S.card := card_sdiff_add_card_inter _ _
        rw [he,hkS] at hAdd hh
        exact hGate ⟨hh,by omega⟩
      unfold sliceMean
      simp only [sum_congr rfl (fun S hS=>ite_eq_right (hEmpty S hS)),sum_const_zero,zero_div,mul_zero,le_refl]
  simp_rw [hPoint f,sliceMean_sum]
  calc
    _ ≤ ∑ H∈B.powerset,ε*sliceMean R k (fun S=>if S∩B=H then 1 else 0) := sum_le_sum hEach
    _ = ε := by
      rw [←mul_sum,←sliceMean_sum]
      simp_rw [←hNorm,sliceMean_const R k hk,mul_one]

/-- Simultaneous over every adaptive omitted subset of the observed
sample, at a single real row. The only tail is on the canonical clean
sample after removing that row's forbidden set. -/
theorem forest_true_hole_all_omissions_row_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) (k B K : ℕ) (hk : k≤R.card)
    (hB : ∀ z∈R,z≠v → (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B)
    (θ t : ℝ) (hθ : 0≤θ) (hθB : θ*((B:ℝ)+1)≤1) :
    let U := forestHoleExclusion G R v
    let μ := fun j=>sliceMean U j (fun S=>((forestHoleRow G R S v).card:ℝ))
    sliceMean R k (fun S=>if ∃ J⊆S,J.card≤K ∧ v∈residualClosedHole G R (S\J) ∧
        t+(K:ℝ)*((B:ℝ)+1)≤|((forestHoleRow G R (S\J) v).card:ℝ)-μ (S∩U).card| then 1 else 0)≤
      2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*t) := by
  classical
  dsimp only
  let U := forestHoleExclusion G R v
  let T := R\U
  let μ := fun j=>sliceMean U j (fun S=>((forestHoleRow G R S v).card:ℝ))
  let f (H W : Finset V) : ℝ :=
    if t≤|((forestHoleRow G R W v).card:ℝ)-μ (k-H.card)| then 1 else 0
  have hU : U⊆R := (sdiff_subset : R.erase v \ R.filter (G.Adj v)⊆R.erase v).trans (erase_subset _ _)
  have hD : R\T=U := by
    ext x
    simp only [T,mem_sdiff]
    constructor
    · rintro ⟨hR,h⟩
      by_contra hn
      exact h ⟨hR,hn⟩
    · exact fun h=>⟨hU h,fun h'=>h'.2 h⟩
  refine le_trans ?_ (forest_slice_batch_mixture_bound R T sdiff_subset k hk f _ ?_)
  · unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S hS
    obtain ⟨hSR,hK⟩ := mem_powersetCard.mp hS
    have hClean : S\T=S∩U := by
      ext x
      simp only [T,mem_sdiff,mem_inter]
      constructor
      · rintro ⟨hx,hh⟩
        by_contra hn
        exact hh ⟨hSR hx,fun uh=>hn ⟨hx,uh⟩⟩
      · exact fun h=>⟨h.1,fun h'=>h'.2 h.2⟩
    have hCount : k-(S∩T).card=(S∩U).card := by
      have hAdd := card_sdiff_add_card_inter S T
      rw [hClean,hK] at hAdd
      omega
    dsimp only [f]
    rw [hClean,hCount]
    split
    · rename_i hh
      obtain ⟨J,hJ,hJk,hv,herr⟩ := hh
      obtain ⟨hSub,hDist⟩ := forest_adaptive_omission_row G R S J hSR v B K hJk hv hB
      have hMono := card_le_card hSub
      have hMono' : ((forestHoleRow G R (S∩U) v).card:ℝ)≤
          ((forestHoleRow G R (S\J) v).card:ℝ) := by exact_mod_cast hMono
      have hDist' : ((forestHoleRow G R (S\J) v).card:ℝ)≤
          ((forestHoleRow G R (S∩U) v).card:ℝ)+(K:ℝ)*((B:ℝ)+1) := by
        exact_mod_cast hDist
      have hr : |((forestHoleRow G R (S\J) v).card:ℝ)-μ (S∩U).card|≤
          (K:ℝ)*((B:ℝ)+1)+|((forestHoleRow G R (S∩U) v).card:ℝ)-μ (S∩U).card| := by
        let x := ((forestHoleRow G R (S\J) v).card:ℝ)
        let y := ((forestHoleRow G R (S∩U) v).card:ℝ)
        rw [show x-μ (S∩U).card=x-y+(y-μ (S∩U).card) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (by
          rw [abs_of_nonneg (sub_nonneg.mpr hMono')]
          linarith only [hDist']) _)
      change t+(K:ℝ)*((B:ℝ)+1)≤
        |((forestHoleRow G R (S\J) v).card:ℝ)-μ (S∩U).card| at herr
      rw [ite_eq_left (by linarith only [herr,hr])]
    · split <;> norm_num
  · intro H hH hHK hOK
    rw [hD] at hOK ⊢
    let j := k-H.card
    have h := forest_slice_exchange_tail j U hOK
      (fun S=>((forestHoleRow G R S v).card:ℝ)) ((B:ℝ)+1) θ t (by positivity) hθ hθB (by
        intro W x y _ hx hy _ _
        obtain ⟨hxv,hxR⟩ := mem_erase.mp (mem_sdiff.mp hx).1
        obtain ⟨hyv,hyR⟩ := mem_erase.mp (mem_sdiff.mp hy).1
        exact forest_hole_row_swap_lipschitz G R W v x y B (hB x hxR hxv) (hB y hyR hyv))
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k H.card) (sq_nonneg _)) _

/-- All genuine rows and all adaptive omitted sets, with the only
union factor equal to the number of original host vertices. -/
theorem forest_true_hole_all_rows_omissions_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k B K : ℕ) (hk : k≤R.card)
    (hB : ∀ v∈R,∀ z∈R,z≠v → (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B)
    (θ t : ℝ) (hθ : 0≤θ) (hθB : θ*((B:ℝ)+1)≤1) :
    let U (v : V) := forestHoleExclusion G R v
    let μ (v : V) (j : ℕ) := sliceMean (U v) j (fun S=>((forestHoleRow G R S v).card:ℝ))
    sliceMean R k (fun S=>if ∃ v∈R,∃ J⊆S,J.card≤K ∧ v∈residualClosedHole G R (S\J) ∧
        t+(K:ℝ)*((B:ℝ)+1)≤|((forestHoleRow G R (S\J) v).card:ℝ)-μ v (S∩U v).card| then 1 else 0)≤
      (R.card:ℝ)*(2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*t)) := by
  classical
  dsimp only
  let U (v : V) := forestHoleExclusion G R v
  let μ (v : V) (j : ℕ) := sliceMean (U v) j (fun S=>((forestHoleRow G R S v).card:ℝ))
  let E (v : V) (S : Finset V) := ∃ J⊆S,J.card≤K ∧ v∈residualClosedHole G R (S\J) ∧
    t+(K:ℝ)*((B:ℝ)+1)≤|((forestHoleRow G R (S\J) v).card:ℝ)-μ v (S∩U v).card|
  change sliceMean R k (fun S=>if ∃ v∈R,E v S then 1 else 0)≤_
  have hC (v : V) (hv : v∈R) :
      sliceMean R k (fun S=>if E v S then 1 else 0)≤
        2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*t) :=
    forest_true_hole_all_omissions_row_tail G R v k B K hk (hB v hv) θ t hθ hθB
  calc
    _ ≤ sliceMean R k (fun S=>∑ v∈R,if E v S then (1:ℝ) else 0) := by
      apply sliceMean_mono
      intro S
      split
      · rename_i h
        obtain ⟨v,hv,hEv⟩ := h
        have hv' : (if E v S then (1:ℝ) else 0)≤∑ u∈R,if E u S then 1 else 0 :=
          single_le_sum (f:=fun u=>if E u S then (1:ℝ) else 0)
            (fun u (_ : u∈R)=>by split <;> norm_num) hv
        simpa only [ite_eq_left hEv] using hv'
      · exact sum_nonneg (fun _ _=>by split <;> norm_num)
    _ ≤ _ := by
      rw [sliceMean_sum]
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hC : _≤∑ _∈R,
        2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*t))

end
end JSP960.CriticalQuery.FixedSample

