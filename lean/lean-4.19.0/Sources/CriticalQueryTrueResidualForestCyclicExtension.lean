module

public import CriticalQueryTrueResidualForestCyclicLongPath
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestCycleExtension (G : SimpleGraph V) [DecidableRel G.Adj]
    (H R : Finset V) (x : V) (l : ℕ) : Finset (List V) :=
  (forestWalkTail G H x l).filter (fun w=>w.Nodup ∧ Disjoint R w.toFinset)

theorem forest_cycle_extension_first_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (H R : Finset V) (x : V)
    (hRH : R⊆H) (hx : x∈H) (k D l : ℕ) (hk : k≤H.card)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤D) :
    sliceMean H k (fun S=>∑ w∈forestCycleExtension G H R x l,
        if R∪w.toFinset⊆S then 1 else 0)≤
      ((k:ℝ)/H.card)^R.card*((k:ℝ)*(D:ℝ)/H.card)^l := by
  classical
  let W := forestCycleExtension G H R x l
  let p := (k:ℝ)/H.card
  have hp : 0≤p := by unfold p; positivity
  change sliceMean H k (fun S=>∑ w∈W,if R∪w.toFinset⊆S then 1 else 0)≤_
  rw [sliceMean_sum]
  have hc : W.card≤D^l := (card_filter_le _ _).trans (forestWalkTail_card G H D hD x hx l)
  have hc' : (W.card:ℝ)≤(D:ℝ)^l := by exact_mod_cast hc
  calc
    _ ≤ ∑ _w∈W,p^(R.card+l) := by
      apply sum_le_sum
      intro w hw
      obtain ⟨hw,hn,hDis⟩ := mem_filter.mp hw
      obtain ⟨hl,hW⟩ := forestWalkTail_mem G H x l w hw
      have hsub : R∪w.toFinset⊆H := union_subset hRH hW
      have hcard : (R∪w.toFinset).card=R.card+l := by
        rw [card_union_of_disjoint hDis,List.toFinset_card_of_nodup hn,hl]
      simpa only [hcard] using all_positive_slice_le (R∪w.toFinset) H k hsub hk
    _ = (W.card:ℝ)*(p^(R.card+l)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (D:ℝ)^l*p^(R.card+l) := mul_le_mul_of_nonneg_right hc' (pow_nonneg hp _)
    _ = _ := by
      rw [pow_add,show (k:ℝ)*(D:ℝ)/H.card=p*(D:ℝ) by unfold p; ring,mul_pow]
      ring

variable {A : Type*}

/-- All clean continuation paths from marked rooted cycle cores, with the
geometric price summed before conditioning on any one cyclic bag. The
witness may be an actual oriented ring or any larger reserved core. -/
theorem forest_cycle_extension_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (C : Finset A) (R : A→Finset V) (x : A→V) (k D L : ℕ) (hk : k≤H.card)
    (hR : ∀ a∈C,R a⊆H) (hx : ∀ a∈C,x a∈H)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤D)
    (δ : ℝ) (hδ : 0<δ) (hρ : (k:ℝ)*(D:ℝ)/H.card≤1-δ) :
    sliceMean H k (fun S=>∑ a∈C,∑ l∈range L,∑ w∈forestCycleExtension G H (R a) (x a) l,
        if R a∪w.toFinset⊆S then 1 else 0) ≤
      (∑ a∈C,((k:ℝ)/H.card)^(R a).card)/δ := by
  classical
  let ρ := (k:ℝ)*(D:ℝ)/H.card
  let p := (k:ℝ)/H.card
  have hρ0 : 0≤ρ := by unfold ρ; positivity
  have hInv : (∑ l∈range L,ρ^l)≤1/δ := by
    apply (le_div_iff₀ hδ).mpr
    have hS : 0≤∑ l∈range L,ρ^l := sum_nonneg (fun _ _=>pow_nonneg hρ0 _)
    have e (j : ℕ) : (∑ l∈range j,ρ^l)*(1-ρ)=1-ρ^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,add_mul,ih,pow_succ]
        ring
    exact (mul_le_mul_of_nonneg_left (by linarith only [hρ] : δ≤1-ρ) hS).trans
      ((e L).trans_le (by linarith only [pow_nonneg hρ0 L]))
  rw [sliceMean_sum]
  calc
    _ ≤ ∑ a∈C,∑ l∈range L,p^(R a).card*ρ^l := by
      apply sum_le_sum
      intro a ha
      rw [sliceMean_sum]
      exact sum_le_sum (fun l _=>forest_cycle_extension_first_moment G H (R a) (x a)
        (hR a ha) (hx a ha) k D l hk hD)
    _ ≤ _ := by
      simp_rw [←mul_sum]
      rw [div_eq_mul_inv, sum_mul]
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hInv)
        (pow_nonneg (by unfold p; positivity) _)

end
end JSP960.CriticalQuery.FixedSample

