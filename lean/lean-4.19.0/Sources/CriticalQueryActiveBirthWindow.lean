module

public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryAdaptiveFactorial
@[expose] public section

/-!
# A live pair was born in a common bounded processing-time window
This deterministic FIFO argument replaces the private genealogy/host
mixing calculation for the linear rare triple bound. Every live point
has waited at most the queue width at its own birth, and no new root can
be inserted ahead of it.
-/
namespace JSP960.CriticalQuery.FIFO
open Finset
variable {V : Type*} [DecidableEq V]

theorem idxOf_step_of_old (L B : List V) (x : V) (hL : L.Nodup)
    (h : x∈L.tail++B) (hB : x∉B) :
    x∈L ∧ List.idxOf x L = List.idxOf x (L.tail++B)+1 := by
  have hh : x∈L.tail := (List.mem_append.mp h).resolve_right hB
  cases L with
  | nil => simp at hh
  | cons y ys =>
    change x∈ys at hh
    have hxy : y≠x := fun he => (List.nodup_cons.mp hL).1 (he.symm ▸ hh)
    refine ⟨List.mem_cons_of_mem _ hh,?_⟩
    simp only [List.tail_cons]
    rw [List.idxOf_append_of_mem hh,List.idxOf_cons_ne _ hxy]

/-- Expanding backward until the known birth: every step consumes exactly
one earlier slot and all subsequent births are after this point. -/
theorem queue_age_exact (Q born : ℕ→List V) (x : V)
    (hx : ∀ i, (Q i).Nodup) (hs : ∀ i, Q (i+1)=(Q i).tail++born i)
    (b d : ℕ) (ht : ∀ (i : ℕ), b ≤ i → i < b + d → x ∉ born i) (ha : x∈Q (b+d)) :
    x∈Q b ∧ List.idxOf x (Q b) = List.idxOf x (Q (b+d))+d := by
  induction d with
  | zero => simpa using ha
  | succ d ih =>
    have hand : x∈(Q (b+d)).tail++born (b+d) := by
      rw [← hs (b+d)]
      rwa [Nat.add_succ] at ha
    obtain ⟨hp,hs'⟩ := idxOf_step_of_old _ _ x (hx _) hand
      (ht (b+d) (Nat.le_add_right _ _) (by omega))
    rw [← hs (b+d)] at hs'
    obtain ⟨hmem,he⟩ := ih (fun i hib hibd => ht i hib (by omega)) hp
    refine ⟨hmem,?_⟩
    have hf : List.idxOf x (Q b) = List.idxOf x (Q (b+d+1))+(d+1) := by
      rw [he,hs']
      omega
    simpa only [Nat.add_assoc] using hf

theorem active_born_recently (Q born : ℕ→List V) (x : V)
    (hx : ∀ i, (Q i).Nodup) (hs : ∀ i, Q (i+1)=(Q i).tail++born i)
    (t i W : ℕ) (hwidth : ∀ i, (Q i).length≤W)
    (hti : t < i) (hlive : x∈Q i)
    (hno : ∀ j,t < j → j < i → x∉born j) :
    i-t≤W := by
  have hd : (t+1)+(i-(t+1))=i := by omega
  have hh := queue_age_exact Q born x hx hs (t+1) (i-(t+1))
    (fun j hj hj' => hno j (by omega) (by omega)) (by rwa [hd])
  have he := List.idxOf_lt_length_iff.mpr hh.1
  have hlen := hwidth (t+1)
  omega

/-- In a single true active comparison the two birth times lie in the same
backward width window, even if one was born in an earlier cohort. -/
theorem active_pair_birth_band (Q born : ℕ→List V) (x y : V)
    (hn : ∀ i,(Q i).Nodup) (hs : ∀ i,Q (i+1)=(Q i).tail++born i)
    (i tx ty W : ℕ) (hW : ∀ i,(Q i).length≤W)
    (hx : tx < i) (hy : ty < i) (hxl : x∈Q i) (hyl : y∈Q i)
    (hxn : ∀ j,tx < j → j < i → x∉born j) (hyn : ∀ j,ty < j → j < i → y∉born j) :
    tx≤ty+W ∧ ty≤tx+W := by
  have hx' := active_born_recently Q born x hn hs tx i W hW hx hxl hxn
  have hy' := active_born_recently Q born y hn hs ty i W hW hy hyl hyn
  omega

#print axioms active_born_recently
#print axioms active_pair_birth_band
end JSP960.CriticalQuery.FIFO
