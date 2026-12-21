module

public import CriticalQueryTrueResidualWeightedSlice
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestWalkTail (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : V→ℕ→Finset (List V)
  | _, 0 => {[]}
  | x, l+1 => (H.filter (G.Adj x)).biUnion (fun y=>(forestWalkTail G H y l).image (List.cons y))

theorem forestWalkTail_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (x : V) (l : ℕ) (w : List V) (hw : w∈forestWalkTail G H x l) :
    w.length=l ∧ w.toFinset⊆H := by
  induction l generalizing x w with
  | zero =>
      have he : w=[] := mem_singleton.mp hw
      subst w
      simp
  | succ l ih =>
      rw [forestWalkTail,mem_biUnion] at hw
      obtain ⟨y,hy,hy'⟩ := hw
      obtain ⟨v,hv,he⟩ := mem_image.mp hy'
      rw [←he]
      obtain ⟨hl,hH⟩ := ih y v hv
      constructor
      · simp [hl]
      · rw [List.toFinset_cons,insert_subset_iff]
        exact ⟨(mem_filter.mp hy).1,hH⟩

theorem forestWalkTail_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (D : ℕ) (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤D)
    (x : V) (hx : x∈H) (l : ℕ) :
    (forestWalkTail G H x l).card≤D^l := by
  induction l generalizing x with
  | zero => simp [forestWalkTail]
  | succ l ih =>
      rw [forestWalkTail,pow_succ']
      calc
        _ ≤ ∑ y∈H.filter (G.Adj x),((forestWalkTail G H y l).image (List.cons y)).card :=
          card_biUnion_le
        _ ≤ ∑ _y∈H.filter (G.Adj x),D^l :=
          sum_le_sum (fun y hy=>card_image_le.trans (ih y (mem_filter.mp hy).1))
        _ = (H.filter (G.Adj x)).card*D^l := by rw [sum_const,nsmul_eq_mul]; rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (hD x hx)

/-- A genuine fixed-size retained sample has no long simple path except with
the standard degree-envelope first-moment cost. This removes long cycle
cores before comparing short decorated bags, without introducing iid sites. -/
theorem forest_slice_long_path_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (k D l : ℕ) (hk : k≤H.card)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤D) :
    sliceMean H k (fun S=>if ∃ x∈H,∃ w∈forestWalkTail G H x l,
      (x::w).Nodup ∧ (x::w).toFinset⊆S then 1 else 0)≤
      (k:ℝ)*((k:ℝ)*(D:ℝ)/H.card)^l := by
  classical
  let W := H.sigma (fun x=>(forestWalkTail G H x l).filter (fun w=>(x::w).Nodup))
  let f := fun S=>∑ w∈W,(if (w.1::w.2).toFinset⊆S then (1:ℝ) else 0)
  have hPt : sliceMean H k (fun S=>if ∃ x∈H,∃ w∈forestWalkTail G H x l,
      (x::w).Nodup ∧ (x::w).toFinset⊆S then 1 else 0)≤sliceMean H k f := by
    apply sliceMean_mono
    intro S
    split
    · rename_i h
      obtain ⟨x,hx,w,hw,hn,hS⟩ := h
      have hmem : (⟨x,w⟩ : Σ _ : V,List V)∈W := mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨hw,hn⟩⟩
      have hh := single_le_sum (s:=W) (f:=fun v : Σ _ : V,List V =>
        if (v.1::v.2).toFinset⊆S then (1:ℝ) else 0) (fun _ _=>by dsimp only; split <;> norm_num) hmem
      dsimp only at hh
      rw [if_pos hS] at hh
      exact hh
    · exact sum_nonneg (fun _ _=>by split <;> norm_num)
  have hp : 0≤((k:ℝ)/H.card) := by positivity
  have hcon : sliceMean H k f≤(W.card:ℝ)*((k:ℝ)/H.card)^(l+1) := by
    unfold f
    rw [sliceMean_sum]
    calc
      _ ≤ ∑ _w∈W,((k:ℝ)/H.card)^(l+1) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hx,hw⟩ := mem_sigma.mp hw
        obtain ⟨hw,hn⟩ := mem_filter.mp hw
        obtain ⟨hl,hH⟩ := forestWalkTail_mem G H w.1 l w.2 hw
        have hs : (w.1::w.2).toFinset⊆H := by simpa only [List.toFinset_cons,insert_subset_iff] using ⟨hx,hH⟩
        have hc : (w.1::w.2).toFinset.card=l+1 := by rw [List.toFinset_card_of_nodup hn]; simp [hl]
        simpa only [hc] using all_positive_slice_le (w.1::w.2).toFinset H k hs hk
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hc : W.card≤H.card*D^l := by
    unfold W
    rw [card_sigma]
    calc
      _ ≤ ∑ _x∈H,D^l := sum_le_sum (fun x hx=>
        (card_filter_le _ _).trans (forestWalkTail_card G H D hD x hx l))
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  refine hPt.trans (hcon.trans ?_)
  have hc' : (W.card:ℝ)≤(H.card:ℝ)*(D:ℝ)^l := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (pow_nonneg hp _)).trans_eq ?_
  by_cases hH : H.card=0
  · have hk0 : k=0 := by omega
    simp [hk0,hH]
  · have hN : (H.card:ℝ) ≠ 0 := by exact_mod_cast hH
    rw [show (k:ℝ)*(D:ℝ)/H.card=((k:ℝ)/H.card)*(D:ℝ) by ring,
      mul_pow,pow_succ',show (H.card:ℝ)*(D:ℝ)^l*(((k:ℝ)/H.card)*((k:ℝ)/H.card)^l)=
        ((H.card:ℝ)*((k:ℝ)/H.card))*(((k:ℝ)/H.card)^l * (D:ℝ)^l) by ring,
      show (H.card:ℝ)*((k:ℝ)/H.card)=(k:ℝ) by field_simp]

end
end JSP960.CriticalQuery.FixedSample

