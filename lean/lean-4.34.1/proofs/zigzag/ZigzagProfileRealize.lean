module

public import ZigzagProfileShape
public import Response.Zigzag.Residue
@[expose] public section

/-! Realize a rounded profile on any prescribed residual set, with exactly
the required number of blocks of each size. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue
variable {n b k : ℕ} {V D : Block n} {P : Finset (Block n)}

def multiplicity (P : Finset (Block n)) (i : ℕ) :=
  (P.filter (fun D => D.card = i)).card

theorem insert_block (hd : D ⊆ V) (hn : D.card ∈ Ico 1 b)
    (hp : P ∈ parts (V \ D) b k) :
    D ∉ P ∧ insert D P ∈ parts V b (k+1) := by
  obtain ⟨hs,hk,hv,hdis⟩ := mem_filter.mp hp
  have rest (U : Block n) (hu : U ∈ P) : U ⊆ V \ D :=
    mem_powerset.mp (mem_filter.mp (mem_powerset.mp hs hu)).1
  have apart (U : Block n) (hu : U ∈ P) : Disjoint U D :=
    disjoint_left.mpr fun x hx => (mem_sdiff.mp (rest U hu hx)).2
  have hnot : D ∉ P := by
    intro h
    have he := disjoint_self.mp (apart D h)
    have := (mem_Ico.mp hn).1
    simp [he] at this
  refine ⟨hnot,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rw [card_insert_of_notMem hnot,hk],?_,?_⟩⟩
  · intro U hu
    rcases mem_insert.mp hu with rfl|h
    · exact mem_filter.mpr ⟨mem_powerset.mpr hd,hn⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr ((rest U h).trans sdiff_subset),
      (mem_filter.mp (mem_powerset.mp hs h)).2⟩
  · rw [biUnion_insert,hv,id_eq,union_sdiff_self_eq_union,union_eq_right.mpr hd]
  intro U hu W hw hne
  rcases mem_insert.mp hu with rfl|hi <;> rcases mem_insert.mp hw with rfl|hj
  · exact (hne rfl).elim
  · exact (apart _ hj).symm
  · exact apart _ hi
  exact hdis _ hi _ hj hne

theorem realize (f : ℕ → ℕ) (hc : ∑ i ∈ Ico 1 b, f i = k)
    (hs : ∑ i ∈ Ico 1 b, i*f i = V.card) :
    ∃ P ∈ parts V b k, ∀ i ∈ Ico 1 b, multiplicity P i = f i := by
  induction k generalizing V f with
  | zero =>
    have hz (i : ℕ) (hi : i ∈ Ico 1 b) : f i = 0 := by
      have := single_le_sum (f:=f) (fun j _ => Nat.zero_le (f j)) hi
      omega
    rw [sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero])] at hs
    have he := card_eq_zero.mp hs.symm
    subst V
    exact ⟨∅,by simp [parts],fun i hi => by simp [multiplicity,hz i hi]⟩
  | succ k ih =>
    obtain ⟨j,hj,hp⟩ : ∃ j ∈ Ico 1 b, f j ≠ 0 := by
      by_contra! h
      rw [sum_eq_zero h] at hc
      omega
    have hj' : j ≤ V.card := by
      rw [← hs]
      exact (Nat.le_mul_of_pos_right j (by omega : 0 < f j)).trans
        (single_le_sum (f:=fun i => i*f i) (fun i _ => Nat.zero_le _) hj)
    obtain ⟨D,_,hd,hcD⟩ := exists_subsuperset_card_eq (empty_subset V) (by simp) hj'
    let g i := f i - if i = j then 1 else 0
    have hg (i : ℕ) : f i = g i + if i = j then 1 else 0 := by
      unfold g
      split <;> first | omega | subst i;omega
    have eg : ∑ i ∈ Ico 1 b, g i = k := by
      conv at hc => lhs; arg 2; ext i; rw [hg i]
      rw [sum_add_distrib] at hc
      simpa [hj] using hc
    have es : ∑ i ∈ Ico 1 b, i*g i = (V \ D).card := by
      rw [card_sdiff_of_subset hd,hcD]
      have h := sum_congr (s₁:=Ico 1 b) rfl (fun i _ => congrArg (i * ·) (hg i))
      rw [hs] at h
      simp only [mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hj] at h
      omega
    obtain ⟨P,hP,hf⟩ := ih (V:=V \ D) g eg es
    obtain ⟨hD,hQ⟩ := insert_block hd (hcD.symm ▸ hj) hP
    refine ⟨insert D P,hQ,fun i hi => ?_⟩
    rw [hg i,← hf i hi,multiplicity,multiplicity,filter_insert,hcD]
    by_cases h : i = j
    · subst i
      simp [card_insert_of_notMem (show D ∉ P.filter (fun U => U.card = j) from
        fun h => hD (mem_filter.mp h).1)]
    simp [h,Ne.symm h]

#print axioms realize
end Response.Zigzag.Replica.Profile
