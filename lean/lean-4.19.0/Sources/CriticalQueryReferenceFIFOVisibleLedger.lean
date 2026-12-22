module

public import CriticalQueryReferenceFIFOWidthTail
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem reference_ready_physical_card (R : Finset V) (x : Finset V→Bool) (i : ℕ)
    (hi : i<R.card) :
    let s := referenceReadyState R x i
    s.found.card=i+s.queue.length ∧ s.queue.length≤referenceQueueCount R x i+1 ∧
      s.queue.tail.length≤referenceQueueCount R x i := by
  dsimp only
  obtain ⟨hC,hP,hQ,v,L,hActive⟩ := referenceReadyState_clean R x i hi
  have hCard := card_union_of_disjoint hC.disjoint
  rw [←hC.all,hP,List.toFinset_card_of_nodup hC.nodup] at hCard
  refine ⟨hCard,?_,?_⟩
  · have hQ' : ((referenceReadyState R x i).queue.length:ℝ)≤(referenceQueueCount R x i:ℝ)+1 := by
      dsimp [referenceQueueCount]
      rw [hQ]
      split <;> linarith
    exact_mod_cast hQ'
  · have hQ' : ((referenceReadyState R x i).queue.length:ℝ)≤(referenceQueueCount R x i:ℝ)+1 := by
      dsimp [referenceQueueCount]
      rw [hQ]
      split <;> linarith
    have hQnat : (referenceReadyState R x i).queue.length≤referenceQueueCount R x i+1 := by exact_mod_cast hQ'
    rw [hActive,List.tail_cons]
    rw [hActive,List.length_cons] at hQnat
    omega

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem reference_ready_old_card (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) :
    ((referenceReadyState R x i).queue.tail.toFinset).card≤referenceQueueCount R x i :=
  (List.toFinset_card_le _).trans (reference_ready_physical_card R x i hi).2.2

omit [Fintype V] in
/-- The actual physical reference row's visible Hellinger bill on a
width-W corridor. Only the ready state's true remaining quota and
active-tail labels enter the comparison. -/
theorem reference_fifo_ready_visible_bound
    (R : Finset V) (x : Finset V→Bool) (i N W T : ℕ)
    (hi : i<R.card) (hiN : i≤N) (hQ : referenceQueueCount R x i≤W)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    let s := referenceReadyState R x i
    let A := R\s.found
    let L := s.queue.tail.toFinset
    ∀ bin : ↥L→J,
    ∀ b : Option J→ℝ, ∀ hb : (∀ j,0≤b j),
    (∀ j,b (some j)=(R.card:ℝ)*q^2*referenceSlotSize bin j) →
    (∑ j,b j)=(A.card:ℝ)*q →
    hsq (referenceVisibleReportLaw bin q hp hq T A.card) (poiColors b hb T) ≤
      2*(R.card:ℝ)*q^2+
        4*(((N:ℝ)+(W:ℝ)+1)*q^2*(W:ℝ)+(R.card:ℝ)*q^3*(W:ℝ)^2) := by
  dsimp only
  intro bin b hb hbMark hbTot
  let s := referenceReadyState R x i
  let A := R\s.found
  let L := s.queue.tail.toFinset
  have hA : (A.card:ℝ)≤R.card := by exact_mod_cast card_le_card (show A⊆R from sdiff_subset)
  have hL : (L.card:ℝ)≤W := by exact_mod_cast (reference_ready_old_card R x i hi).trans hQ
  have hKnown : s.found.card≤N+W+1 := by
    obtain ⟨hC,hL',_⟩ := reference_ready_physical_card R x i hi
    change s.found.card=i+s.queue.length at hC
    change s.queue.length≤referenceQueueCount R x i+1 at hL'
    omega
  have hSub := (referenceReadyState_clean R x i hi).1.found
  have hD : (R.card:ℝ)-A.card=(s.found.card:ℝ) := by
    unfold A
    rw [card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)]
    ring
  have hD' : (s.found.card:ℝ)≤(N:ℝ)+W+1 := by exact_mod_cast hKnown
  have hL₂ : (L.card:ℝ)^2≤(W:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hL _
  have H := reference_visible_report_to_common_ideal bin q hp hq R.card T A.card hA b hb hbMark hbTot
  apply H.trans
  have h1 := mul_le_mul_of_nonneg_right hA (sq_nonneg q)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hD' (sq_nonneg q)) hL
    (Nat.cast_nonneg _) (by positivity : 0≤((N:ℝ)+W+1)*q^2)
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_right hA (pow_nonneg hp _)) hL₂
    (sq_nonneg _) (by positivity : 0≤(R.card:ℝ)*q^3)
  simp only [Fintype.card_coe]
  change 2*(A.card:ℝ)*q^2+
    4*(((R.card:ℝ)-A.card)*q^2*(L.card:ℝ)+(A.card:ℝ)*q^3*(L.card:ℝ)^2)≤_
  rw [hD]
  linarith

end
end JSP960.CriticalQuery.Reference
