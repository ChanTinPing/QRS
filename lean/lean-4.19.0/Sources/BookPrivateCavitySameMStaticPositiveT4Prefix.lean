module


public import BookPrivateCavitySameMStaticPositiveT4Exchange
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
universe u
variable {W : Type u} [Fintype W]

def degeneracyEmbeddings (A : W → W → Bool) (R : Finset (ℕ × ℕ)) (m : ℕ) :=
  {f : Fin m ↪ W // ∀ i j : Fin m, (i.val,j.val) ∈ R → A (f i) (f j)=true}

noncomputable instance (A : W → W → Bool) (R : Finset (ℕ × ℕ)) (m : ℕ) :
    Fintype (degeneracyEmbeddings A R m) := by
  classical
  unfold degeneracyEmbeddings
  exact Fintype.ofFinite _

abbrev degeneracySlot {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R m) :=
  {z : W // (∀ i : Fin m, f.1 i ≠ z) ∧ ∀ i : Fin m, (i.val,m) ∈ R → A (f.1 i) z=true}

noncomputable instance {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R m) : Fintype (degeneracySlot f) := by
  classical
  exact Fintype.ofFinite _

noncomputable def degeneracyDrop {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R (m+1)) : degeneracyEmbeddings A R m :=
  ⟨Fin.castSuccEmb.trans f.1, fun i j h => f.2 i.castSucc j.castSucc h⟩

noncomputable def degeneracyAppend {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (hR : ∀ a b, (a,b)∈R → a<b) (f : degeneracyEmbeddings A R m) (z : degeneracySlot f) :
    degeneracyEmbeddings A R (m+1) := by
  let g : Fin (m+1) → W := Fin.snoc f.1 z.1
  have hg : Function.Injective g := by
    intro x
    refine Fin.lastCases ?_ (fun i=>?_) x <;> intro y h
    · refine Fin.lastCases (fun _=>rfl) (fun j hj=> ?_) y h
      simp only [g,Fin.snoc_last, Fin.snoc_castSucc] at hj
      exact (z.2.1 j hj.symm).elim
    · refine Fin.lastCases (fun hi=>?_) (fun j hj=> ?_) y h
      · simp only [g,Fin.snoc_last, Fin.snoc_castSucc] at hi
        exact (z.2.1 i hi).elim
      · simp only [g,Fin.snoc_castSucc] at hj
        exact congrArg Fin.castSucc (f.1.injective hj)
  refine ⟨⟨g,hg⟩,?_⟩
  intro i j hij
  refine Fin.lastCases (fun hi=>?_) (fun a hi=>?_) i hij
  · have h := hR _ _ hi
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ j.isLt) h).elim
  · refine Fin.lastCases (fun hlast=>?_) (fun b hcast=>?_) j hi
    · simpa only [g,Function.Embedding.coeFn_mk,Fin.snoc_castSucc,Fin.snoc_last] using z.2.2 a hlast
    · simpa only [g,Function.Embedding.coeFn_mk,Fin.snoc_castSucc] using f.2 a b hcast

noncomputable def degeneracySplit {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R (m+1)) : Σ g : degeneracyEmbeddings A R m, degeneracySlot g :=
  ⟨degeneracyDrop f, f.1 (Fin.last m), ⟨fun i h => Fin.ne_of_lt (Fin.castSucc_lt_last i) (f.1.injective h),
    fun i h => f.2 i.castSucc (Fin.last m) h⟩⟩

noncomputable def degeneracyEquiv {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (hR : ∀ a b, (a,b)∈R → a<b) :
    degeneracyEmbeddings A R (m+1) ≃ (Σ f : degeneracyEmbeddings A R m, degeneracySlot f) := by
  refine ⟨degeneracySplit, (fun f=>degeneracyAppend hR f.1 f.2), ?_, ?_⟩
  · intro f
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [degeneracyAppend,degeneracySplit]
    · simp [degeneracyAppend,degeneracySplit,degeneracyDrop]
  · rintro ⟨f,z⟩
    have h : degeneracyDrop (degeneracyAppend hR f z)=f := by
      apply Subtype.ext
      ext i
      change Fin.snoc (α := fun _ : Fin (m+1) => W) f.1 z.1 i.castSucc = f.1 i
      simp
    apply Sigma.ext h
    have transportSub (a b : degeneracyEmbeddings A R m) (hab : a=b)
        (x : degeneracySlot a) (y : degeneracySlot b)
        (hxy : x.1=y.1) : HEq x y := by
      subst b
      exact heq_of_eq (Subtype.ext hxy)
    apply transportSub _ _ h
    change Fin.snoc (α := fun _ : Fin (m+1) => W) f.1 z.1 (Fin.last m) = z.1
    simp

theorem degeneracy_count_step {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (hR : ∀ a b, (a,b)∈R → a<b) :
    Fintype.card (degeneracyEmbeddings A R (m+1)) =
      ∑ f : degeneracyEmbeddings A R m, Fintype.card (degeneracySlot f) := by
  classical
  rw [Fintype.card_congr (degeneracyEquiv hR),Fintype.card_sigma]


theorem degeneracy_slot_card_sandwich {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R m) :
    let raw := Fintype.card {z : W // ∀ i : Fin m, (i.val,m)∈R → A (f.1 i) z=true}
    raw - m ≤ Fintype.card (degeneracySlot f) ∧ Fintype.card (degeneracySlot f) ≤ raw := by
  classical
  let S : Finset W := Finset.univ.filter (fun z => ∀ i : Fin m, (i.val,m)∈R → A (f.1 i) z=true)
  let U : Finset W := Finset.univ.map f.1
  have hU : U.card = m := by simp [U]
  have hCard : Fintype.card (degeneracySlot f) = (S \ U).card := by
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    refine ⟨fun z=>⟨z.1,?_⟩, fun z=>⟨z.1,?_⟩, fun z=>Subtype.ext rfl, fun z=>Subtype.ext rfl⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2.2⟩,?_⟩
      intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hz
      exact z.2.1 i hi
    · obtain ⟨hs,hu⟩ := Finset.mem_sdiff.mp z.2
      exact ⟨fun i hi=>hu (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩), (Finset.mem_filter.mp hs).2⟩
  have hRaw : Fintype.card {z : W // ∀ i : Fin m, (i.val,m)∈R → A (f.1 i) z=true} = S.card := by
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun z=>by simp [S])
  simp only [hCard,hRaw]
  exact ⟨hU ▸ Finset.le_card_sdiff U S, Finset.card_le_card Finset.sdiff_subset⟩

theorem degeneracy_count_step_bounds {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m l u : ℕ}
    (hR : ∀ a b, (a,b)∈R → a<b)
    (hSlot : ∀ f : degeneracyEmbeddings A R m,
      let raw := Fintype.card {z : W // ∀ i : Fin m, (i.val,m)∈R → A (f.1 i) z=true}
      l ≤ raw ∧ raw ≤ u) :
    Fintype.card (degeneracyEmbeddings A R m)*(l-m) ≤ Fintype.card (degeneracyEmbeddings A R (m+1)) ∧
    Fintype.card (degeneracyEmbeddings A R (m+1)) ≤ Fintype.card (degeneracyEmbeddings A R m)*u := by
  classical
  rw [degeneracy_count_step hR]
  have hf (f : degeneracyEmbeddings A R m) : l-m ≤ Fintype.card (degeneracySlot f) ∧
      Fintype.card (degeneracySlot f) ≤ u :=
    ⟨(Nat.sub_le_sub_right (hSlot f).1 _).trans (degeneracy_slot_card_sandwich f).1,
      (degeneracy_slot_card_sandwich f).2.trans (hSlot f).2⟩
  have hLower := Finset.sum_le_sum (s := (Finset.univ : Finset (degeneracyEmbeddings A R m)))
    (fun f _=> (hf f).1)
  have hUpper := Finset.sum_le_sum (s := (Finset.univ : Finset (degeneracyEmbeddings A R m)))
    (fun f _=> (hf f).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using! And.intro hLower hUpper


noncomputable def backwardNeighbours (R : Finset (ℕ × ℕ)) (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (i.val,m)∈R)

theorem degeneracy_raw_of_neighbours {A : W → W → Bool} {R : Finset (ℕ × ℕ)} {m : ℕ}
    (f : degeneracyEmbeddings A R m) :
    let b := backwardNeighbours R m
    (b.card=0 → Fintype.card {z : W // ∀ i : Fin m,(i.val,m)∈R → A (f.1 i) z=true}=Fintype.card W) ∧
    (b.card=1 → ∃ x : W, Fintype.card {z : W // ∀ i : Fin m,(i.val,m)∈R → A (f.1 i) z=true} =
      Fintype.card {z : W // A x z=true}) ∧
    (b.card=2 → ∃ x y : W, x≠y ∧ Fintype.card {z : W // ∀ i : Fin m,(i.val,m)∈R → A (f.1 i) z=true} =
      Fintype.card {z : W // A x z=true ∧ A y z=true}) := by
  classical
  let b := backwardNeighbours R m
  change (b.card=0 → _) ∧ (b.card=1 → _) ∧ (b.card=2 → _)
  have hb (i : Fin m) : i∈b ↔ (i.val,m)∈R := by simp [b,backwardNeighbours]
  have hr (z : W) : (∀ i : Fin m,(i.val,m)∈R → A (f.1 i) z=true) ↔
      ∀ i∈b,A (f.1 i) z=true :=
    ⟨fun h i hi => h i ((hb i).mp hi), fun h i hi=>h i ((hb i).mpr hi)⟩
  constructor
  · intro h
    have he := Finset.card_eq_zero.mp h
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (p := fun z:W=> _) (fun z=>by simp [hr z,he]))
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    exact ⟨f.1 i,Fintype.card_congr (Equiv.subtypeEquivRight (fun z=>by simp [hr z,hi]))⟩
  · intro h
    obtain ⟨i,j,hij,hb2⟩ := Finset.card_eq_two.mp h
    exact ⟨f.1 i,f.1 j, f.1.injective.ne hij,
      Fintype.card_congr (Equiv.subtypeEquivRight (fun z=>by simp [hr z,hb2]))⟩

end JSP960.BookPrivateCavity.SameM

