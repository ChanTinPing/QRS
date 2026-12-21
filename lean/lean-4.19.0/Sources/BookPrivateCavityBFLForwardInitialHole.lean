module

public import BookPrivateCavityBFLForwardInterior
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

def bflInitialHole (y : ℕ) : LadderState :=
  ⟨y+2,some y,{(y,y+1),(y+1,y+2)}⟩

def swapInitialHole (y : ℕ) : Equiv.Perm (Fin (y+2+1)) :=
  Equiv.swap ⟨y+1,by omega⟩ ⟨y+2,by omega⟩

def initialHoleRoots {y N : ℕ} (u : Fin (y+2+1) → Fin N) : Fin (y+2) → Fin N :=
  Fin.init (fun i => u (swapInitialHole y i))

def insertInitialHole {y N : ℕ} (f : Fin (y+2) → Fin N) (x : Fin N) :
    Fin (y+2+1) → Fin N :=
  fun i => Fin.snoc (α := fun _ : Fin (y+2+1) => Fin N) f x (swapInitialHole y i)

@[simp] theorem insertInitialHole_roots {y N : ℕ} (f : Fin (y+2) → Fin N)
    (x : Fin N) : initialHoleRoots (insertInitialHole f x) = f := by
  funext i
  change Fin.snoc (α := fun _ : Fin (y+2+1) => Fin N) f x
      (swapInitialHole y (swapInitialHole y i.castSucc)) = f i
  simp [swapInitialHole]

@[simp] theorem insertInitialHole_early {y N : ℕ} (f : Fin (y+2) → Fin N)
    (x : Fin N) (j : ℕ) (hj : j ≤ y) :
    insertInitialHole f x ⟨j,by omega⟩ = f ⟨j,by omega⟩ := by
  have h₁ : (⟨j,by omega⟩ : Fin (y+2+1)) ≠ ⟨y+1,by omega⟩ := by
    intro h
    have h' : j = y+1 := congrArg Fin.val h

    omega
  have h₂ : (⟨j,by omega⟩ : Fin (y+2+1)) ≠ ⟨y+2,by omega⟩ := by
    intro h
    have h' : j = y+2 := congrArg Fin.val h

    omega
  rw [insertInitialHole,swapInitialHole,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  exact Fin.snoc_castSucc (α := fun _ : Fin (y+2+1) => Fin N) x f ⟨j,by omega⟩

@[simp] theorem insertInitialHole_hole {y N : ℕ} (f : Fin (y+2) → Fin N) (x : Fin N) :
    insertInitialHole f x ⟨y+1,by omega⟩ = x := by
  simp [insertInitialHole,swapInitialHole,show (⟨y+2,by omega⟩ : Fin (y+2+1)) = Fin.last (y+2) by rfl]

@[simp] theorem insertInitialHole_last {y N : ℕ} (f : Fin (y+2) → Fin N) (x : Fin N) :
    insertInitialHole f x ⟨y+2,by omega⟩ = f (Fin.last (y+1)) := by
  simp only [insertInitialHole,swapInitialHole,Equiv.swap_apply_right]
  exact Fin.snoc_castSucc (α := fun _ : Fin (y+2+1) => Fin N) x f (Fin.last (y+1))

theorem insertInitialHole_recovers {y N : ℕ} (u : Fin (y+2+1) → Fin N) :
    insertInitialHole (initialHoleRoots u) (u ⟨y+1,by omega⟩) = u := by
  let w := fun i => u (swapInitialHole y i)
  have hLast : w (Fin.last (y+2)) = u ⟨y+1,by omega⟩ := by
    unfold w swapInitialHole
    change u (Equiv.swap ⟨y+1,by omega⟩ (Fin.last (y+2)) (Fin.last (y+2))) = _
    rw [Equiv.swap_apply_right]
  funext i
  change Fin.snoc (α := fun _ : Fin (y+2+1) => Fin N) (Fin.init w)
    (u ⟨y+1,by omega⟩) (swapInitialHole y i) = u i
  rw [← hLast,Fin.snoc_init_self]
  simp [w,swapInitialHole]

theorem bflInitialHole_good {y : ℕ} : LadderGood (bflInitialHole y) := by
  refine ⟨by simp [bflInitialHole],?_,?_⟩
  · intro e he
    simp only [bflInitialHole,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [bflInitialHole]
  · intro x hx
    simp [bflInitialHole] at hx
    subst x
    simp [bflInitialHole]

/-- At the nonconsecutive initial cut, the sole unmapped vertex is
precisely the degree-two gap between the two prescribed anchors. -/
theorem bflInitialHole_pretest (s : LadderState) (hs : LadderGood s) :
    let y := s.last;
    let t := ladderAppend (ladderAppend s none) (some y);
    let I := Finset.range (y+1) ∪ {y+2};
    forwardCoreTests t I = (bflInitialHole y).edges := by
  let y := s.last
  let I : Finset ℕ := Finset.range (y+1) ∪ {y+2}
  change forwardCoreTests (ladderAppend (ladderAppend s none) (some y)) I = _
  have hm (i : ℕ) : i ∈ I ↔ i ≤ y ∨ i = y+2 := by simp [I,or_comm]
  ext e
  simp only [forwardCoreTests,bflInitialHole,ladderAppend,Finset.mem_filter,Finset.mem_insert,
    Finset.mem_singleton,hm]
  constructor
  · rintro ⟨h | h | h | h,hn⟩
    · subst e; exact (hn ⟨Or.inl le_rfl,Or.inr rfl⟩).elim
    · exact Or.inr h
    · exact Or.inl h
    · have hs := (hs.2.1 _ h)
      exact (hn ⟨Or.inl (hs.1.le.trans hs.2),Or.inl hs.2⟩).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),by simp; omega⟩
    · exact ⟨Or.inr (Or.inl rfl),by simp; omega⟩


noncomputable def initialHoleCommon {y N : ℕ}
    (g : Graph) (f : Fin (y+2) → Fin N) : Finset (Fin N) := by
  classical
  exact bflHostNeighbors g (f ⟨y,by omega⟩) ∩ bflHostNeighbors g (f (Fin.last (y+1)))

theorem bflInitialHole_insert_iff {y N : ℕ} (hy : 1 ≤ y)
    (g : Graph) (f : Fin (y+2) → Fin N) (hf : Function.Injective f) (x : Fin N) :
    insertInitialHole f x ∈ restrictedRoster (bflInitialHole y) bflInitialHole_good.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (fun u => initialHoleRoots u=f) ↔
      x ∈ forwardCandidates f (initialHoleCommon g f) := by
  classical
  have hInj : Function.Injective (insertInitialHole f x) ↔ ∀ j, f j ≠ x := by
    constructor
    · intro h j hj
      have hs : Function.Injective (Fin.snoc (α := fun _ : Fin (y+2+1) => Fin N) f x) := by
        intro a b hab
        have hh := h (show insertInitialHole f x ((swapInitialHole y).symm a) =
            insertInitialHole f x ((swapInitialHole y).symm b) from by simpa [insertInitialHole] using hab)
        exact (swapInitialHole y).symm.injective hh
      have he : j.castSucc = Fin.last (y+2) := hs
        ((Fin.snoc_castSucc (α := fun _ : Fin (y+2+1) => Fin N) x f j).trans
          (hj.trans (Fin.snoc_last (α := fun _ : Fin (y+2+1) => Fin N) x f).symm))
      have hh := congrArg Fin.val he
      simp at hh
      omega
    · intro h
      exact (forward_snoc_injective f hf x h).comp (swapInitialHole y).injective
  have hP (j : ℕ) (hj : j ≤ y) : bflVertex (bflInitialHole y) (insertInitialHole f x) j =
      (f ⟨j,by omega⟩).val := by
    unfold bflVertex
    rw [dite_eq_left (by change j < y+2+1; omega)]
    exact congrArg Fin.val (insertInitialHole_early f x j hj)
  have hX : bflVertex (bflInitialHole y) (insertInitialHole f x) (y+1) = x.val := by
    unfold bflVertex
    rw [dite_eq_left (by change y+1 < y+2+1; omega)]
    exact congrArg Fin.val (insertInitialHole_hole f x)
  have hR : bflVertex (bflInitialHole y) (insertInitialHole f x) (y+2) =
      (f (Fin.last (y+1))).val := by
    unfold bflVertex
    rw [dite_eq_left (by change y+2 < y+2+1; omega)]
    exact congrArg Fin.val (insertInitialHole_last f x)
  have hC : canonicalEdge x.val (f (Fin.last (y+1))).val =
      canonicalEdge (f (Fin.last (y+1))).val x.val := by unfold canonicalEdge; rw [min_comm,max_comm]
  have hRoot0 := insertInitialHole_early f x 0 (by omega)
  have hRoot1 := insertInitialHole_early f x 1 hy
  have hChoices : x ∈ initialHoleCommon g f ↔
      canonicalEdge (f ⟨y,by omega⟩).val x.val ∈ g ∧
      canonicalEdge (f (Fin.last (y+1))).val x.val ∈ g := by
    simp [initialHoleCommon,bflHostNeighbors]
  let A := ladderLiveRoster (bflInitialHole y) bflInitialHole_good.1 N
    (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g
  have hMem : insertInitialHole f x ∈ restrictedRoster (bflInitialHole y) bflInitialHole_good.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (fun u => initialHoleRoots u=f) ↔
      insertInitialHole f x ∈ A ∧ initialHoleRoots (insertInitialHole f x) = f := by
    unfold restrictedRoster
    exact @Finset.mem_filter (Fin (y+2+1) → Fin N) (fun u => initialHoleRoots u = f)
      (fun u => Classical.propDecidable (initialHoleRoots u = f)) A (insertInitialHole f x)
  have hBase := bflRootedCopies_mem_iff (bflInitialHole y) bflInitialHole_good.1 N
    (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (insertInitialHole f x)
  change insertInitialHole f x ∈ A ↔ _ at hBase
  rw [hMem,hBase]
  simp only [
    insertInitialHole_roots,
    true_and,and_true,forwardCandidates,Finset.mem_sdiff,hChoices,Finset.mem_image,
    Finset.mem_univ, true_and,not_exists]
  constructor
  · rintro ⟨hIn,_,_,he⟩
    have h₁ := he (y,y+1) (by simp [bflInitialHole])
    have h₂ := he (y+1,y+2) (by simp [bflInitialHole])
    exact ⟨⟨by simpa only [hP y le_rfl,hX] using h₁,
        by simpa only [hX,hR,hC] using h₂⟩,hInj.mp hIn⟩
  · rintro ⟨⟨hL,hR'⟩,hn⟩
    refine ⟨hInj.mpr hn,hRoot0,hRoot1,?_⟩
    intro e he
    simp only [bflInitialHole,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · simpa only [hP y le_rfl,hX] using hL
    · simpa only [hX,hR,hC] using hR'


theorem bflInitialHole_count_eq {y N : ℕ} (hy : 1 ≤ y)
    (g : Graph) (f : Fin (y+2) → Fin N) (hf : Function.Injective f) :
    (restrictedRoster (bflInitialHole y) bflInitialHole_good.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (fun u => initialHoleRoots u=f)).card =
      (forwardCandidates f (initialHoleCommon g f)).card := by
  classical
  symm
  refine Finset.card_bij (fun x _ => insertInitialHole f x)
    (fun x hx => (bflInitialHole_insert_iff hy g f hf x).mpr hx) ?_ ?_
  · intro a _ b _ h
    have h' := congrFun h (⟨y+1,by omega⟩ : Fin (y+2+1))
    simpa only [insertInitialHole_hole] using h'
  · intro u hu
    have hu' := hu
    simp only [restrictedRoster,Finset.mem_filter] at hu'
    have hRoot : initialHoleRoots u = f := hu'.2
    let x := u (⟨y+1,by omega⟩ : Fin (y+2+1))
    have hEq : insertInitialHole f x = u := by
      rw [← hRoot]
      exact insertInitialHole_recovers u
    exact ⟨x,(bflInitialHole_insert_iff hy g f hf x).mp (hEq.symm ▸ hu),hEq⟩

theorem bflInitialHole_count_bounds {y N : ℕ} (hy : 1 ≤ y)
    (g : Graph) (f : Fin (y+2) → Fin N) (hf : Function.Injective f)
    {dl du cl cu B : ℕ} (hB : y+2 ≤ B) (H : BFLForwardHostBounds (N:=N) g dl du cl cu) :
    let M := (restrictedRoster (bflInitialHole y) bflInitialHole_good.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (fun u => initialHoleRoots u=f)).card;
    cl-B ≤ M ∧ M ≤ cu := by
  dsimp only
  rw [bflInitialHole_count_eq hy g f hf]
  have hn : f ⟨y,by omega⟩ ≠ f (Fin.last (y+1)) := by
    intro h
    have hh := congrArg Fin.val (hf h)
    change y = y+1 at hh
    omega
  have hC := H.codegree _ _ hn
  have hF := forwardCandidates_card f (initialHoleCommon g f)
  exact ⟨(Nat.sub_le_sub_left hB _).trans ((Nat.sub_le_sub_right hC.1 _).trans hF.1),
    hF.2.trans hC.2⟩

end JSP960.BookPrivateCavity



