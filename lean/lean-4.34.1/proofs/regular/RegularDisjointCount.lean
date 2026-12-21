module

public import RegularMaximal
@[expose] public section

/-!
# Exact count of maximal-support selections

Mark one selected pattern of the last type. Removing it gives a maximal
selection with one fewer pattern and an admissible disjoint insertion.
Counting the two descriptions yields the exact factorial factors.
-/

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

variable {I : Type} [Fintype I] [DecidableEq I] {n d : ℕ}

private theorem mem_maximal_iff {C A : Families I n d} {L k : I → ℕ} :
    A ∈ maximal C L k ↔
      (∀ i, A i ⊆ C i ∧ (A i).card = k i) ∧
        (vertices (bundle A)).card = totalSize L k := by
  simp only [maximal, mem_filter, Fintype.mem_piFinset, mem_powersetCard]

private theorem vertices_biUnion {J : Type} (s : Finset J)
    (f : J → Pins (socket n d)) :
    vertices (s.biUnion f) = s.biUnion (fun j => vertices (f j)) := by
  ext v
  simp only [vertices, mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨e, ⟨j, hj, he⟩, rfl⟩ | ⟨e, ⟨j, hj, he⟩, rfl⟩)
    · exact ⟨j, hj, Or.inl ⟨e, he, rfl⟩⟩
    · exact ⟨j, hj, Or.inr ⟨e, he, rfl⟩⟩
  · rintro ⟨j, hj, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩⟩
    · exact Or.inl ⟨e, ⟨j, hj, he⟩, rfl⟩
    · exact Or.inr ⟨e, ⟨j, hj, he⟩, rfl⟩

private theorem vertices_union (P Q : Pins (socket n d)) :
    vertices (P ∪ Q) = vertices P ∪ vertices Q := by
  ext v
  simp only [vertices, image_union, mem_union]
  tauto

omit [DecidableEq I] in
private theorem support_le_total {C A : Families I n d} {L k : I → ℕ}
    (hs : ∀ i, ∀ P ∈ C i, (vertices P).card = L i)
    (hA : ∀ i, A i ⊆ C i ∧ (A i).card = k i) :
    (vertices (bundle A)).card ≤ totalSize L k := by
  simp only [bundle, vertices_biUnion, id_eq, totalSize]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le.trans ?_)
  have h : (∑ P ∈ A i, (vertices P).card) = ∑ _ ∈ A i, L i :=
    sum_congr rfl fun P hP => hs i P ((hA i).1 hP)
  rw [h, sum_const, (hA i).2, nsmul_eq_mul]
  exact le_of_eq (Nat.mul_comm _ _)

private def insertAt (A : Families I n d) (i : I) (P : Pins (socket n d)) :
    Families I n d := Function.update A i (insert P (A i))

private def eraseAt (A : Families I n d) (i : I) (P : Pins (socket n d)) :
    Families I n d := Function.update A i ((A i).erase P)

private def step (k : I → ℕ) (i : I) : I → ℕ :=
  Function.update k i (k i + 1)

private theorem totalSize_step (L k : I → ℕ) (i : I) :
    totalSize L (step k i) = totalSize L k + L i := by
  unfold totalSize
  rw [← sum_erase_add (s := univ) (f := fun j => L j * step k i j) (mem_univ i),
    ← sum_erase_add (s := univ) (f := fun j => L j * k j) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, L j * step k i j) = ∑ j ∈ univ.erase i, L j * k j := by
    exact sum_congr rfl fun j hj => by rw [step, Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, step, Function.update_self, Nat.mul_add, Nat.mul_one, add_assoc]

omit [Fintype I] in
private theorem insert_eraseAt (A : Families I n d) (i : I) {P : Pins (socket n d)}
    (hP : P ∈ A i) : insertAt (eraseAt A i P) i P = A := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [insertAt, eraseAt, Function.update_self, insert_erase hP]
  · simp only [insertAt, eraseAt, Function.update_of_ne h]

omit [Fintype I] in
private theorem erase_insertAt (A : Families I n d) (i : I) {P : Pins (socket n d)}
    (hP : P ∉ A i) : eraseAt (insertAt A i P) i P = A := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [eraseAt, insertAt, Function.update_self, erase_insert hP]
  · simp only [eraseAt, insertAt, Function.update_of_ne h]

private theorem bundle_insertAt (A : Families I n d) (i : I) (P : Pins (socket n d)) :
    bundle (insertAt A i P) = P ∪ bundle A := by
  ext e
  simp only [bundle, mem_union, mem_biUnion, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨j,Q,hQ,he⟩
    by_cases h : j = i
    · subst j
      simp only [insertAt, Function.update_self, mem_insert] at hQ
      rcases hQ with rfl | hQ
      · exact Or.inl he
      · exact Or.inr ⟨i,Q,hQ,he⟩
    · exact Or.inr ⟨j,Q,by simpa only [insertAt, Function.update_of_ne h] using hQ,he⟩
  · rintro (he | ⟨j,Q,hQ,he⟩)
    · exact ⟨i,P,by simp [insertAt],he⟩
    · refine ⟨j,Q,?_,he⟩
      by_cases h : j = i
      · subst j
        simpa only [insertAt, Function.update_self] using mem_insert_of_mem hQ
      · simpa only [insertAt, Function.update_of_ne h] using hQ

omit [DecidableEq I] in
private theorem selected_vertices_subset (A : Families I n d) (i : I)
    {P : Pins (socket n d)} (hP : P ∈ A i) : vertices P ⊆ vertices (bundle A) := by
  simp only [bundle, vertices_biUnion, id_eq]
  intro v hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨P,hP,hv⟩⟩

omit [DecidableEq I] in
private theorem fresh_not_mem (A : Families I n d) (i : I)
    {P : Pins (socket n d)} (hP : 0 < (vertices P).card)
    (hd : Disjoint (vertices P) (vertices (bundle A))) : P ∉ A i := by
  intro h
  obtain ⟨v,hv⟩ := card_pos.mp hP
  exact (disjoint_left.mp hd hv (selected_vertices_subset A i h hv)).elim

private theorem remove_maximal {C A : Families I n d} {L k : I → ℕ} (i : I)
    {P : Pins (socket n d)} (hA : A ∈ maximal C L (step k i)) (hP : P ∈ A i)
    (hs : ∀ j, ∀ Q ∈ C j, (vertices Q).card = L j) :
    eraseAt A i P ∈ maximal C L k ∧ Disjoint (vertices P) (vertices (bundle (eraseAt A i P))) := by
  obtain ⟨hsel, htotal⟩ := mem_maximal_iff.mp hA
  let B := eraseAt A i P
  have hselB (j : I) : B j ⊆ C j ∧ (B j).card = k j := by
    by_cases h : j = i
    · subst j
      refine ⟨?_, ?_⟩
      · simpa only [B, eraseAt, Function.update_self] using (erase_subset P (A i)).trans (hsel i).1
      have hcard := (hsel i).2
      simp only [step, Function.update_self] at hcard
      simp only [B, eraseAt, Function.update_self, card_erase_of_mem hP, hcard, Nat.add_sub_cancel]
    · simpa only [B, eraseAt, step, Function.update_of_ne h] using hsel j
  have hv := support_le_total hs hselB
  have hsize := hs i P ((hsel i).1 hP)
  have hU : (vertices P ∪ vertices (bundle B)).card = totalSize L k + L i := by
    rw [← vertices_union, ← bundle_insertAt, insert_eraseAt A i hP, htotal, totalSize_step]
  have hle := card_union_le (s := vertices P) (t := vertices (bundle B))
  rw [hsize, hU] at hle
  have he : (vertices (bundle B)).card = totalSize L k := by omega
  refine ⟨mem_maximal_iff.mpr ⟨hselB, he⟩, ?_⟩
  change Disjoint (vertices P) (vertices (bundle B))
  apply card_union_eq_card_add_card.mp
  rw [hU, hsize, he, Nat.add_comm]

private theorem add_maximal {C B : Families I n d} {L k : I → ℕ} (i : I)
    {P : Pins (socket n d)} (hB : B ∈ maximal C L k) (hP : P ∈ C i)
    (hsize : (vertices P).card = L i) (hl : 0 < L i)
    (hd : Disjoint (vertices P) (vertices (bundle B))) :
    insertAt B i P ∈ maximal C L (step k i) := by
  obtain ⟨hsel, htotal⟩ := mem_maximal_iff.mp hB
  have hnot := fresh_not_mem B i (hsize.symm ▸ hl) hd
  apply mem_maximal_iff.mpr
  refine ⟨?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp only [insertAt, step, Function.update_self, insert_subset_iff, hP, (hsel i).1,
        card_insert_of_notMem hnot, (hsel i).2, true_and]
    · simpa only [insertAt, step, Function.update_of_ne h] using hsel j
  · rw [bundle_insertAt, vertices_union, card_union_of_disjoint hd, hsize, htotal, totalSize_step,
      Nat.add_comm]

private theorem sigmaSubtype_ext {X Y : Type} {p : X → Y → Prop}
    {a b : Σ x : X, {y : Y // p x y}} (hx : a.1 = b.1) (hy : a.2.val = b.2.val) :
    a = b := by
  rcases a with ⟨x,a⟩
  rcases b with ⟨y,b⟩
  dsimp only at hx hy
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext hy)

private def localChoices (C B : Families I n d) (i : I) : Finset (Pins (socket n d)) :=
  (C i).filter fun P => Disjoint (vertices P) (vertices (bundle B))

private def markedEquiv (C : Families I n d) (L k : I → ℕ) (i : I) (hl : 0 < L i)
    (hs : ∀ j, ∀ P ∈ C j, (vertices P).card = L j) :
    (Σ A : ↥(maximal C L (step k i)), ↥(A.val i)) ≃
      (Σ B : ↥(maximal C L k), ↥(localChoices C B.val i)) where
  toFun x :=
    let h := remove_maximal i x.1.property x.2.property hs
    let hp := (mem_maximal_iff.mp x.1.property).1 i |>.1 x.2.property
    ⟨⟨eraseAt x.1.val i x.2.val,h.1⟩,⟨x.2.val,mem_filter.mpr ⟨hp,h.2⟩⟩⟩
  invFun x :=
    let h := mem_filter.mp x.2.property
    ⟨⟨insertAt x.1.val i x.2.val, add_maximal i x.1.property h.1 (hs i _ h.1) hl h.2⟩,
      ⟨x.2.val, by simp only [insertAt, Function.update_self, mem_insert_self]⟩⟩
  left_inv x := sigmaSubtype_ext (Subtype.ext (insert_eraseAt x.1.val i x.2.property)) rfl
  right_inv x := by
    have h := mem_filter.mp x.2.property
    have hp : 0 < (vertices x.2.val).card := (hs i _ h.1).symm ▸ hl
    exact sigmaSubtype_ext (Subtype.ext (erase_insertAt x.1.val i (fresh_not_mem _ i hp h.2))) rfl

private theorem count_step (C : Families I n d) (L k : I → ℕ) (r : I → ℝ)
    (i : I) (hl : 0 < L i)
    (hs : ∀ j, ∀ P ∈ C j, (vertices P).card = L j)
    (hc : ∀ j (s : Finset (Fin n)),
      (((C j).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L j) (n-s.card) * ((d:ℝ)^(L j) * r j)) :
    ((k i : ℝ) + 1) * ((maximal C L (step k i)).card : ℝ) =
      ((maximal C L k).card : ℝ) *
        (fresh (L i) (n-totalSize L k) * ((d:ℝ)^(L i) * r i)) := by
  have h := Fintype.card_congr (markedEquiv C L k i hl hs)
  simp only [Fintype.card_sigma, Fintype.card_coe] at h
  have hreal :
      (∑ A : ↥(maximal C L (step k i)), ((A.val i).card : ℝ)) =
        ∑ B : ↥(maximal C L k), ((localChoices C B.val i).card : ℝ) := by
    exact_mod_cast h
  have hleft (A : ↥(maximal C L (step k i))) :
      ((A.val i).card : ℝ) = (k i : ℝ) + 1 := by
    have ha : (A.val i).card = k i + 1 := by
      simpa only [step, Function.update_self] using ((mem_maximal_iff.mp A.property).1 i).2
    exact_mod_cast ha
  have hright (B : ↥(maximal C L k)) :
      ((localChoices C B.val i).card : ℝ) =
        fresh (L i) (n-totalSize L k) * ((d:ℝ)^(L i) * r i) := by
    rw [localChoices, hc, (mem_maximal_iff.mp B.property).2]
  simp only [hleft, hright, sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe] at hreal
  exact (mul_comm _ _).trans hreal

private theorem maximal_zero (C : Families I n d) (L : I → ℕ) :
    maximal C L (fun _ => 0) = {fun _ => ∅} := by
  have hb : bundle (fun _ : I => (∅ : Finset (Pins (socket n d)))) = ∅ := by
    ext e
    simp [bundle]
  simp [maximal, totalSize, powersetCard_zero, Fintype.piFinset_singleton, hb, vertices]

private theorem fresh_add (a b n : ℕ) (h : a ≤ n) :
    fresh (a+b) n = fresh a n * fresh b (n-a) := by
  unfold fresh
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [Nat.cast_add, Nat.cast_sub h]
  ring

private theorem factMean_succ_mul (r : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * factMean r (k+1) = factMean r k * r := by
  have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold factMean
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [hp.ne']

private theorem factorial_product_step (r : I → ℝ) (k : I → ℕ) (i : I) :
    ((k i : ℝ)+1) * (∏ j, factMean (r j) (step k i j)) =
      (∏ j, factMean (r j) (k j)) * r i := by
  have h : (∏ j ∈ univ.erase i, factMean (r j) (step k i j)) =
      ∏ j ∈ univ.erase i, factMean (r j) (k j) := by
    exact prod_congr rfl fun j hj => by rw [step, Function.update_of_ne (mem_erase.mp hj).1]
  rw [← prod_erase_mul univ (fun j => factMean (r j) (step k i j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => factMean (r j) (k j)) (mem_univ i),
    h, step, Function.update_self]
  rw [mul_left_comm, factMean_succ_mul, mul_assoc]

private def mainCount (L k : I → ℕ) (r : I → ℝ) (n d : ℕ) : ℝ :=
  fresh (totalSize L k) n * ((d:ℝ)^(totalSize L k) * ∏ j, factMean (r j) (k j))

private theorem mainCount_step (L k : I → ℕ) (r : I → ℝ) (i : I) (hn : totalSize L k ≤ n) :
    ((k i:ℝ)+1) * mainCount L (step k i) r n d =
      mainCount L k r n d * (fresh (L i) (n-totalSize L k) * ((d:ℝ)^(L i) * r i)) := by
  unfold mainCount
  rw [totalSize_step, fresh_add _ _ _ hn, pow_add]
  calc
    _ = (fresh (totalSize L k) n * fresh (L i) (n-totalSize L k) *
          ((d:ℝ)^(totalSize L k) * (d:ℝ)^(L i))) *
        (((k i:ℝ)+1) * ∏ j, factMean (r j) (step k i j)) := by ring
    _ = _ := by rw [factorial_product_step]; ring

private theorem sum_step (k : I → ℕ) (i : I) : (∑ j, step k i j) = (∑ j, k j) + 1 := by
  simpa only [totalSize, one_mul] using totalSize_step (fun _ => 1) k i

/-- Every fixed typed multiplicity has the exact falling-product count
provided the disjoint insertions have their stated one-pattern counts. -/
theorem maximal_card (C : Families I n d) (L k : I → ℕ) (r : I → ℝ)
    (hl : ∀ i, 0 < L i)
    (hs : ∀ i, ∀ P ∈ C i, (vertices P).card = L i)
    (hc : ∀ i (s : Finset (Fin n)),
      (((C i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L i) (n-s.card) * ((d:ℝ)^(L i) * r i))
    (hn : totalSize L k ≤ n) :
    ((maximal C L k).card : ℝ) =
      fresh (totalSize L k) n * ((d:ℝ)^(totalSize L k) * ∏ i, factMean (r i) (k i)) := by
  change ((maximal C L k).card : ℝ) = mainCount L k r n d
  have aux (m : ℕ) : ∀ v : I → ℕ, (∑ i, v i) = m → totalSize L v ≤ n →
      ((maximal C L v).card : ℝ) = mainCount L v r n d := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hm hv
      by_cases h : ∀ i, v i = 0
      · rw [show v = fun _ => 0 from funext h]
        simp [maximal_zero, mainCount, totalSize, fresh, factMean]
      · obtain ⟨i,hi⟩ := not_forall.mp h
        let u := Function.update v i (v i - 1)
        have hstep : step u i = v := by
          funext j
          by_cases hji : j = i
          · subst j
            simp only [step, u, Function.update_self]
            omega
          · simp only [step, u, Function.update_of_ne hji]
        have hdec : (∑ j, u j) < m := by
          have h := sum_step u i
          rw [hstep, hm] at h
          omega
        have hsize : totalSize L u ≤ n := by
          have h := totalSize_step L u i
          rw [hstep] at h
          omega
        have hV := count_step C L u r i (hl i) hs hc
        have hF := mainCount_step (d := d) L u r i hsize
        rw [ih _ hdec u rfl hsize] at hV
        rw [hstep] at hV hF
        exact mul_left_cancel₀ (by positivity) (hV.trans hF.symm)
  exact aux _ k rfl hn

end Response.Regular.PairingLimit
