module

public import Response.Cube.Normalize
public import Mathlib.Data.List.Permutation
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Sequential
variable {d : ℕ}

def lists (K : Finset (Edge d)) := K.toList.permutations.toFinset

theorem lists_card (K : Finset (Edge d)) : (lists K).card = K.card.factorial := by
  rw [lists,List.toFinset_card_of_nodup (List.nodup_permutations _ K.nodup_toList),
    List.length_permutations,Finset.length_toList]

theorem lists_mem {K : Finset (Edge d)} {l : List (Edge d)} :
    l ∈ lists K ↔ l.Nodup ∧ l.toFinset = K := by
  rw [lists,List.mem_toFinset,List.mem_permutations]
  refine ⟨fun h => ⟨h.nodup_iff.mpr K.nodup_toList,?_⟩,?_⟩
  · ext e
    simp [h.mem_iff]
  · rintro ⟨nd,eq⟩
    apply (List.perm_ext_iff_of_nodup nd K.nodup_toList).mpr
    intro e
    rw [Finset.mem_toList,← eq,List.mem_toFinset]

theorem cons_mem {K : Finset (Edge d)} {e : Edge d} {l : List (Edge d)} :
    e :: l ∈ lists K ↔ e ∈ K ∧ l ∈ lists (K.erase e) := by
  rw [lists_mem,lists_mem,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨no,nd⟩,rfl⟩
    exact ⟨mem_insert_self _ _,nd,(erase_insert (by simpa using no)).symm⟩
  · rintro ⟨he,nd,eq⟩
    have no : e ∉ l := by rw [← List.mem_toFinset,eq]; simp
    exact ⟨⟨no,nd⟩,by rw [eq,insert_erase he]⟩

theorem split (K : Finset (Edge d)) (ne : K.Nonempty) (f : List (Edge d) → ℝ) :
    ∑ l ∈ lists K, f l = ∑ e ∈ K, ∑ l ∈ lists (K.erase e), f (e :: l) := by
  let T := K.sigma (fun e => lists (K.erase e))
  let cons := fun p : Σ _ : Edge d, List (Edge d) => p.1 :: p.2
  have inj : Function.Injective cons := by
    rintro ⟨x,l⟩ ⟨y,m⟩ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  have eq : lists K = T.image cons := by
    ext l
    constructor
    · intro hl
      cases l with
      | nil =>
        have e := (lists_mem.mp hl).2
        exact False.elim (ne.ne_empty e.symm)
      | cons e l => exact mem_image.mpr ⟨⟨e,l⟩,mem_sigma.mpr (cons_mem.mp hl),rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact cons_mem.mpr (mem_sigma.mp hp)
  rw [eq,sum_image inj.injOn]
  exact sum_sigma _ _ _

theorem all_orders (d : ℕ) : lists (univ : Finset (Edge d)) = univ.image schedule := by
  ext l
  rw [lists_mem,mem_image]
  constructor
  · rintro ⟨nd,eq⟩
    obtain ⟨π,hπ⟩ := schedule_of_list l nd (by
      rw [← List.toFinset_card_of_nodup nd,eq,card_univ])
    exact ⟨π,mem_univ _,hπ⟩
  · rintro ⟨π,_,rfl⟩
    exact ⟨nodup_schedule π,by ext e; simp [mem_schedule]⟩

end Response.Cube.Sequential
