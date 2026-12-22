module

public import CriticalQueryTrueResidualForestActualHoleRowCenter
public import CriticalQueryTrueResidualForestActualHoleVariance
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestHoleSizeCenterBudget (N : ℝ) (k D : ℕ) (σ : ℝ) : ℝ :=
  (k:ℝ)*(2*(((D:ℝ)+1)/(N-k))^2+((D:ℝ)+1)*k/(N*(N-k)))+(k:ℝ)/N*(σ+1)

def forestHoleRowCenterBudget (N N₀ : ℝ) (k D B K : ℕ) (d σ : ℝ) : ℝ :=
  (k:ℝ)*(2*((D:ℝ)/(N₀-k))^2+(D:ℝ)*k/(N₀*(N₀-k)))+
    (k:ℝ)/N₀*(σ+((B:ℝ)+1))+d*((K:ℝ)/N₀+(k:ℝ)*((D:ℝ)+1)/(N*N₀))

/-- A common physical corridor for all rows of all nearby holes. Both
unit-scale row mass and parent host size are centered against the same
retention factor. The only union is over labels, not omitted sets. -/
theorem forest_actual_hole_all_centered_rows (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D B K : ℕ)
    (hRoom : k<R.card-(D+1))
    (hSmall : 2*D≤R.card-(D+1)-k) (hSize : 2*(D+1)≤R.card-k)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,y≠x → (R.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (p d σ : ℝ) (hp : 0≤p) (hd : d=p*(R.card:ℝ))
    (hδ : ∀ y∈R,|((R.filter (G.Adj y)).card:ℝ)-d|≤σ)
    (θs θr ts tr : ℝ) (hθs : 0≤θs) (hθr : 0≤θr)
    (hθD : θs*((D:ℝ)+1)≤1) (hθB : θr*((B:ℝ)+1)≤1) :
    let N := (R.card:ℝ)
    let N₀ := ((R.card-(D+1):ℕ):ℝ)
    let eₛ := forestHoleSizeCenterBudget N k D σ
    let eᵣ := forestHoleRowCenterBudget N N₀ k D B K d σ
    let E := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*eᵣ+σ+
      p*(ts+(K:ℝ)*((D:ℝ)+1)+N*eₛ)
    sliceMean R k (fun S=>if ∃ J⊆S,J.card≤K ∧
      ∃ v∈residualClosedHole G R (S\J),
        E≤|(∑ y∈residualClosedHole G R (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G R (S\J)).card:ℝ)| then 1 else 0)≤
      2*Real.exp ((k:ℝ)*(θs*((D:ℝ)+1))^2-θs*ts)+
        N*(2*Real.exp ((k:ℝ)*(θr*((B:ℝ)+1))^2-θr*tr)) := by
  classical
  dsimp only
  let N := (R.card:ℝ)
  let N₀ := ((R.card-(D+1):ℕ):ℝ)
  let eₛ := forestHoleSizeCenterBudget N k D σ
  let eᵣ := forestHoleRowCenterBudget N N₀ k D B K d σ
  let E := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*eᵣ+σ+
    p*(ts+(K:ℝ)*((D:ℝ)+1)+N*eₛ)
  let c := Real.exp (-((k:ℝ)/N)*d)
  let f := fun S=>((residualClosedHole G R S).card:ℝ)
  let μs := sliceMean R k f
  let U := forestHoleExclusion G R
  let μr (v : V) (m : ℕ) := sliceMean (U v) m (fun S=>((forestHoleRow G R S v).card:ℝ))
  let BS (S : Finset V) := ∃ J⊆S,J.card≤K ∧ ts+(K:ℝ)*((D:ℝ)+1)≤|f (S\J)-μs|
  let BR (S : Finset V) := ∃ v∈R,∃ J⊆S,J.card≤K ∧ v∈residualClosedHole G R (S\J) ∧
    tr+(K:ℝ)*((B:ℝ)+1)≤|((forestHoleRow G R (S\J) v).card:ℝ)-μr v (S∩U v).card|
  have hk : k<R.card := hRoom.trans_le (Nat.sub_le _ _)
  have hdn : 0≤d := hd.symm ▸ mul_nonneg hp (Nat.cast_nonneg _)
  have hSizeC : |μs-N*c|≤N*eₛ :=
    forest_hole_size_mean_center G R k D hk hSize hDeg d σ hdn hδ
  have hBS : sliceMean R k (fun S=>if BS S then 1 else 0)≤
      2*Real.exp ((k:ℝ)*(θs*((D:ℝ)+1))^2-θs*ts) :=
    forest_hole_size_all_omissions_tail G R k D K hk.le hDeg θs ts hθs hθD
  have hBR : sliceMean R k (fun S=>if BR S then 1 else 0)≤
      N*(2*Real.exp ((k:ℝ)*(θr*((B:ℝ)+1))^2-θr*tr)) :=
    forest_true_hole_all_rows_omissions_tail G R k B K hk.le hB θr tr hθr hθB
  refine le_trans (b:=sliceMean R k (fun S=>(if BS S then (1:ℝ) else 0)+(if BR S then 1 else 0)))
    ?_ (by rw [sliceMean_add]; exact add_le_add hBS hBR)
  unfold sliceMean at ⊢
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S hS
  split
  · rename_i hbad
    obtain ⟨J,hJS,hJK,v,hv,he⟩ := hbad
    have hSR := (mem_powersetCard.mp hS).1
    have hSk := (mem_powersetCard.mp hS).2
    have hvR := ((mem_residualClosedHole_iff G R (S\J) v).mp hv).1
    have hvU := ((forest_in_hole_iff_avoid G R R (S\J) (sdiff_subset.trans hSR) v).mp hv).2
    have hmJ : (S\U v).card≤K := by
      have hSub : S\U v⊆J := by
        intro x hx
        obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
        by_cases hxJ : x∈J
        · exact hxJ
        · exact False.elim (hxU (hvU (mem_sdiff.mpr ⟨hxS,hxJ⟩)))
      exact (card_le_card hSub).trans hJK
    let m := (S∩U v).card
    have hm : m≤k := (card_le_card inter_subset_left).trans_eq hSk
    have hmK : k-m≤K := by
      have he := card_sdiff_add_card_inter S (U v)
      rw [hSk] at he
      change (S\U v).card+m=k at he
      omega
    have hRC : |μr v m-d*c|≤(D:ℝ)*eᵣ+σ :=
      forest_hole_row_mean_center G R v hvR k m D B K hm hmK hRoom hSmall hDeg
        (hB v hvR) d σ hdn hδ
    by_cases hbS : BS S
    · rw [ite_eq_left hbS]; split <;> norm_num
    · by_cases hbR : BR S
      · rw [ite_eq_right hbS,ite_eq_left hbR]; norm_num
      · exfalso
        have hs : |f (S\J)-μs|<ts+(K:ℝ)*((D:ℝ)+1) :=
          lt_of_not_ge (fun hh=>hbS ⟨J,hJS,hJK,hh⟩)
        have hr : |((forestHoleRow G R (S\J) v).card:ℝ)-μr v m|<tr+(K:ℝ)*((B:ℝ)+1) :=
          lt_of_not_ge (fun hh=>hbR ⟨v,hvR,J,hJS,hJK,hv,hh⟩)
        let X := ((forestHoleRow G R (S\J) v).card:ℝ)
        let Y := f (S\J)
        have hr' : |X-d*c|<tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*eᵣ+σ := by
          rw [show X-d*c=(X-μr v m)+(μr v m-d*c) by ring]
          exact (abs_add_le _ _).trans_lt (by linarith only [hr,hRC])
        have hs' : |Y-N*c|≤ts+(K:ℝ)*((D:ℝ)+1)+N*eₛ := by
          rw [show Y-N*c=(Y-μs)+(μs-N*c) by ring]
          exact (abs_add_le _ _).trans (add_le_add hs.le hSizeC)
        rw [forest_adj_degree_card] at he
        change E≤|X-p*Y| at he
        have hx : X-p*Y=(X-d*c)-p*(Y-N*c) := by rw [hd]; unfold N; ring
        rw [hx] at he
        have ht := abs_sub (X-d*c) (p*(Y-N*c))
        rw [abs_mul,abs_of_nonneg hp] at ht
        have hsize := mul_le_mul_of_nonneg_left hs' hp
        unfold E at he
        linarith only [he,ht,hr',hsize]
  · split <;> split <;> norm_num

/-- Averaging the concrete good-row guard gives exactly the exception
used by the true signed-density variance theorem. -/
theorem forest_actual_single_omission_bad_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k : ℕ) (p E β : ℝ)
    (h : sliceMean R k (fun S=>if ∃ J⊆S,J.card≤1 ∧
      ∃ v∈residualClosedHole G R (S\J),
        E≤|(∑ y∈residualClosedHole G R (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G R (S\J)).card:ℝ)| then 1 else 0)≤β) :
    sliceMean R k (fun S=>if ForestGoodHoleRows G R S p E then 0 else 1)≤β := by
  classical
  refine (sliceMean_mono R k _ _ ?_).trans h
  intro S
  by_cases hs : ForestGoodHoleRows G R S p E
  · rw [ite_eq_left hs]
    split <;> norm_num
  · rw [ite_eq_right hs]
    have he : ∃ J⊆S,J.card≤1 ∧
      ∃ v∈residualClosedHole G R (S\J),
        E≤|(∑ y∈residualClosedHole G R (S\J),forestAdjMatrix G v y)-
          p*((residualClosedHole G R (S\J)).card:ℝ)| := by
      unfold ForestGoodHoleRows at hs
      dsimp only at hs
      push Not at hs
      obtain ⟨z,hz,v,hv,hr⟩ := hs
      refine ⟨{z},singleton_subset_iff.mpr hz,by simp,v,?_,?_⟩
      · simpa only [sdiff_singleton_eq_erase] using hv
      · simpa only [sdiff_singleton_eq_erase] using hr.le
    rw [ite_eq_left he]

omit [DecidableEq V] in
theorem forest_slice_second_moment_tail (R : Finset V) (k : ℕ) (hk : k≤R.card)
    (f : Finset V→ℝ) (ν μ t : ℝ) (hν : forestSliceVariance R k f≤ν)
    (hμ : |sliceMean R k f|≤μ) (ht : 0<t) :
    sliceMean R k (fun S=>if t≤|f S| then 1 else 0)≤(ν+μ^2)/t^2 := by
  classical
  have hμ₂ : (sliceMean R k f)^2≤μ^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hμ 2)
  have h₂ : sliceMean R k (fun S=>(f S)^2)≤ν+μ^2 := by
    rw [forest_slice_variance_expand R k hk f] at hν
    linarith only [hν,hμ₂]
  have hT : sliceMean R k (fun S=>if t≤|f S| then 1 else 0)≤
      sliceMean R k (fun S=>(1/t^2)*(f S)^2) := by
    apply sliceMean_mono
    intro S
    split
    · rename_i h
      have hh := pow_le_pow_left₀ ht.le h 2
      rw [sq_abs] at hh
      have ht' := pow_pos ht 2
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ ht').mpr (by simpa only [one_mul] using hh)
    · positivity
  rw [sliceMean_smul,one_div_mul_eq_div] at hT
  exact hT.trans (div_le_div_of_nonneg_right h₂ (sq_nonneg _))

end
end JSP960.CriticalQuery.FixedSample

