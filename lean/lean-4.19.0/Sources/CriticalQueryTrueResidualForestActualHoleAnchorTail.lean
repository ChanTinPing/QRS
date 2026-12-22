module

public import CriticalQueryTrueResidualForestActualHoleNeighborRMS
public import CriticalQueryTrueResidualForestActualHoleGood
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestAnchorMomentBias (N N₀ k D B K d : ℝ) : ℝ :=
  k*(2*(D/(N₀-k))^2+D*k/(N₀*(N₀-k)))+k/N₀*(B+1)+d*(K/N₀+k*(D+1)/(N*N₀))

/-- One actual slice tail covers all adaptive omitted sets. The surviving
row is centered at its own source degree, with only a neighboring L² error. -/
theorem forest_omission_anchor_rows_tail (G : SimpleGraph X) [DecidableRel G.Adj]
    (R : Finset X) (k D B K : ℕ) (hRoom : k<R.card-(D+1))
    (hSmall : 2*D≤R.card-(D+1)-k)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,y≠x → (R.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (d θ tr : ℝ) (hd : 0≤d) (hθ : 0≤θ) (hθB : θ*((B:ℝ)+1)≤1) :
    let N := (R.card:ℝ)
    let N₀ := ((R.card-(D+1):ℕ):ℝ)
    let c := Real.exp (-((k:ℝ)/N)*d)
    let degree := fun v=>((R.filter (G.Adj v)).card:ℝ)
    let e := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestAnchorMomentBias N N₀ k D B K d
    sliceMean R k (fun S=>if ∃ J⊆S,J.card≤K ∧
      ∃ v∈residualClosedHole G R (S\J),
        e+(k:ℝ)/N₀*(∑ y∈R.filter (G.Adj v),|degree y-d|) ≤
          |((forestHoleRow G R (S\J) v).card:ℝ)-c*degree v|
        then 1 else 0)≤N*(2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*tr)) := by
  classical
  dsimp only
  let N := (R.card:ℝ)
  let N₀ := ((R.card-(D+1):ℕ):ℝ)
  let c := Real.exp (-((k:ℝ)/N)*d)
  let degree := fun v=>((R.filter (G.Adj v)).card:ℝ)
  let e := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestAnchorMomentBias N N₀ k D B K d
  let U := forestHoleExclusion G R
  let μr (v : X) (m : ℕ) := sliceMean (U v) m (fun S=>((forestHoleRow G R S v).card:ℝ))
  let BR (S : Finset X) := ∃ v∈R,∃ J⊆S,J.card≤K ∧ v∈residualClosedHole G R (S\J) ∧
    tr+(K:ℝ)*((B:ℝ)+1)≤|((forestHoleRow G R (S\J) v).card:ℝ)-μr v (S∩U v).card|
  have hk : k<R.card := hRoom.trans_le (Nat.sub_le _ _)
  have hBR : sliceMean R k (fun S=>if BR S then 1 else 0)≤
      N*(2*Real.exp ((k:ℝ)*(θ*((B:ℝ)+1))^2-θ*tr)) :=
    forest_true_hole_all_rows_omissions_tail G R k B K hk.le hB θ tr hθ hθB
  refine le_trans ?_ hBR
  unfold sliceMean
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
    have hRC : |μr v m-c*degree v|≤(D:ℝ)*forestAnchorMomentBias N N₀ k D B K d+
        (k:ℝ)/N₀*(∑ y∈R.filter (G.Adj v),|degree y-d|) := by
      have h := forest_hole_row_mean_anchor_rms G R v hvR k m D B K hm hmK hRoom hSmall hDeg (hB v hvR) d hd
      simpa only [mul_comm c] using! h
    have hbad' : BR S := by
      refine ⟨v,hvR,J,hJS,hJK,hv,?_⟩
      have hTri := abs_sub_le ((forestHoleRow G R (S\J) v).card:ℝ) (μr v m) (c*degree v)
      change e+(k:ℝ)/N₀*(∑ y∈R.filter (G.Adj v),|degree y-d|)≤
        |((forestHoleRow G R (S\J) v).card:ℝ)-c*degree v| at he
      dsimp only [e] at he
      linarith only [he,hTri,hRC]
    simp [hbad']
  · split <;> norm_num

end
end JSP960.CriticalQuery.Predictable

