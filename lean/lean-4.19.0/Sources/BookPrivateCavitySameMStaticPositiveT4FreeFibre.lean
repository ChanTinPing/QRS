module

public import BookPrivateCavitySameMStaticPositiveT4FreeBasic
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open Reservoir
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev t4CommonRoster (A : V→V→Bool) (x y : V) :=
  (univ : Finset V).filter (fun z=>A x z=true ∧ A y z=true)

abbrev t4BookEmbeddings (A : V→V→Bool) (r : ℕ) :=
  {f : (Bool ⊕ Fin r)↪V // t4BookQuery A f=true}

abbrev t4BookFibres (A : V→V→Bool) (r : ℕ) :=
  Σ x : V, Σ y : {y : V // y∈(univ : Finset V).erase x}, Fin r↪{z // z∈t4CommonRoster A x y.val}

def t4BookFibreEquiv (A : V→V→Bool) (h0 : ∀ x,A x x=false) (r : ℕ) :
    t4BookEmbeddings A r ≃ t4BookFibres A r where
  toFun f := by
    let x := f.val (.inl true)
    let y := f.val (.inl false)
    have hxy : y≠x := fun h=>Bool.false_ne_true (Sum.inl.inj (f.val.injective h))
    have he : ∀ b i,A (f.val (.inl b)) (f.val (.inr i))=true := of_decide_eq_true f.property
    exact ⟨x,⟨y,mem_erase.mpr ⟨hxy,mem_univ _⟩⟩,
      ⟨(fun i=>⟨f.val (.inr i),mem_filter.mpr ⟨mem_univ _,he true i,he false i⟩⟩),
        fun _ _ h=>Sum.inr.inj (f.val.injective (congrArg Subtype.val h))⟩⟩
  invFun d := by
    rcases d with ⟨x,y,g⟩
    let f : (Bool⊕Fin r)→V := Sum.elim (fun b=>if b then x else y.val) (fun i=>(g i).val)
    have hy : y.val≠x := ne_of_mem_erase y.property
    have hg (i : Fin r) : A x (g i).val=true ∧ A y.val (g i).val=true :=
      (mem_filter.mp (g i).property).2
    have hLeft (b : Bool) (i : Fin r) : f (.inl b) ≠ f (.inr i) := by
      cases b
      · intro h
        change y.val=(g i).val at h
        have hA := (hg i).2
        rw [←h,h0] at hA
        cases hA
      · intro h
        change x=(g i).val at h
        have hA := (hg i).1
        rw [←h,h0] at hA
        cases hA
    have hInject : Function.Injective f := by
      intro u v h
      rcases u with b|i <;> rcases v with c|j
      · cases b <;> cases c
        · rfl
        · exact False.elim (hy h)
        · exact False.elim (hy h.symm)
        · rfl
      · exact False.elim (hLeft b j h)
      · exact False.elim (hLeft c i h.symm)
      · exact congrArg Sum.inr (g.injective (Subtype.ext h))
    refine ⟨⟨f,hInject⟩,decide_eq_true ?_⟩
    intro b i
    cases b
    · exact (hg i).2
    · exact (hg i).1
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rcases i with b|j
    · cases b <;> rfl
    · rfl
  right_inv d := by
    rcases d with ⟨x,⟨y,hy⟩,g⟩
    rfl

theorem t4_book_total_fibres (A : V→V→Bool) (h0 : ∀ x,A x x=false) (r : ℕ) :
    t4BookTotal A r =
      ∑ x : V,∑ y∈(univ : Finset V).erase x,((t4FullCodegree A x y).descFactorial r:ℝ) := by
  classical
  have hC : t4BookTotal A r = (Fintype.card (t4BookEmbeddings A r):ℝ) := by
    unfold t4BookTotal bit t4BookEmbeddings
    rw [Fintype.card_subtype,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro f _
    by_cases h : t4BookQuery A f=true <;> simp [h]
  rw [hC,Fintype.card_congr (t4BookFibreEquiv A h0 r)]
  unfold t4BookFibres
  simp only [Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [←Finset.sum_attach ((univ : Finset V).erase x)]
  rfl

theorem t4_free_bonferroni_count (A : V→V→Bool) (h0 : ∀ x,A x x=false) :
    (Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1)-t4BookTotal A 1+
      t4BookTotal A 2/2-t4BookTotal A 3/6≤2*((freeFullSites A).card:ℝ) := by
  classical
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    have hN : 1≤Fintype.card V := Fintype.card_pos
    have hCard : (∑ x : V,∑ _y∈(univ : Finset V).erase x,(1:ℝ)) =
        (Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1) := by
      simp [nsmul_eq_mul,card_erase_of_mem (mem_univ _),Nat.cast_sub hN]
      ring
    rw [←t4_free_ordered_pairs_eq,←hCard,t4_book_total_fibres A h0 1,t4_book_total_fibres A h0 2,
      t4_book_total_fibres A h0 3]
    simp only [Finset.sum_div,←sum_sub_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    let j := t4FullCodegree A x y
    have h1 : (j.descFactorial 1:ℝ)=(j:ℝ) := by simp
    have h2 : (j.descFactorial 2:ℝ)/2=(j.choose 2:ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      norm_num
    have h3 : (j.descFactorial 3:ℝ)/6=(j.choose 3:ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      norm_num [Nat.factorial]
    change 1-(j.descFactorial 1:ℝ)+(j.descFactorial 2:ℝ)/2-(j.descFactorial 3:ℝ)/6≤_
    rw [h1,h2,h3]
    exact t4_free_bonferroni_point j
  · have he : IsEmpty V := not_nonempty_iff.mp hV
    letI : IsEmpty V := he
    simp [t4_book_total_fibres A h0]
end
end JSP960.BookPrivateCavity.SameM
