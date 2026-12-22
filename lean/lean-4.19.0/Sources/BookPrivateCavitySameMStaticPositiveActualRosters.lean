module


public import BookPrivateCavitySameMStaticPositiveOverlapCertificate
public import BookPrivateCavitySameMStaticPositiveMomentTransfer
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def positivePathEmbeddingQuery (A : V→V→Bool) (L : ℕ) (f : PositivePathVertex L↪V) : Prop :=
  (∀ i : Fin L,A (f (.inr i.castSucc)) (f (.inr i.succ))=true) ∧
  ∀ i : Fin (L+1),A (f (.inl (alternatingPathSide i))) (f (.inr i))=true

noncomputable def positivePathEmbeddingBool (A : V→V→Bool) (L : ℕ) (f : PositivePathVertex L↪V) : Bool := by
  classical
  exact decide (positivePathEmbeddingQuery A L f)

def chordToPathEmbedding (L : ℕ) (f : PositiveChordVertex L↪V) : PositivePathVertex L↪V :=
  ⟨fun x=>f (.inl x),fun _ _ h=>Sum.inl.inj (f.injective h)⟩

def positiveChordEmbeddingQuery (A : V→V→Bool) (L : ℕ) (f : PositiveChordVertex L↪V) : Prop :=
  positivePathEmbeddingQuery A L (chordToPathEmbedding L f) ∧
    A (f (.inl (.inr 0))) (f (.inr ()))=true ∧ A (f (.inl (.inr (Fin.last L)))) (f (.inr ()))=true

noncomputable def positiveChordEmbeddingBool (A : V→V→Bool) (L : ℕ) (f : PositiveChordVertex L↪V) : Bool := by
  classical
  exact decide (positiveChordEmbeddingQuery A L f)

omit [DecidableEq V] in
theorem literalPositivePath_count (A : V→V→Bool) (L : ℕ) :
    literalPositiveCount (Ω:=Unit) (fun f _=>positivePathEmbeddingBool A L f) () =
      (Fintype.card (staticLabelledAlternatingPath A L):ℝ) := by
  classical
  have hEq : Fintype.card (staticLabelledAlternatingPath A L) =
      ((Finset.univ : Finset (PositivePathVertex L↪V)).filter (fun f=>positivePathEmbeddingQuery A L f)).card := by
    exact Fintype.card_of_subtype _ (fun _ => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      exact Iff.rfl)
  rw [hEq]
  unfold literalPositiveCount
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,positivePathEmbeddingBool,decide_eq_true_eq]

noncomputable def positiveChordQuery_equiv_fresh (A : V→V→Bool) (L : ℕ) :
    {f : PositiveChordVertex L↪V // positiveChordEmbeddingQuery A L f} ≃ staticLabelledAlternatingFreshChord A L where
  toFun f := by
    let p : staticLabelledAlternatingPath A L := ⟨chordToPathEmbedding L f.1,f.2.1⟩
    refine ⟨p,f.1 (.inr ()),(staticLabelledAlternatingFreshChord_mem A p _).mpr ⟨?_,f.2.2.1,f.2.2.2⟩⟩
    intro i h
    exact nomatch (f.1.injective h : Sum.inr ()=Sum.inl i)
  invFun f :=
    ⟨staticLabelledFreshChord_embedding f,⟨f.1.2,((staticLabelledAlternatingFreshChord_mem A f.1 f.2.1).mp f.2.2).2⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    cases i with
    | inl => rfl
    | inr j => cases j; rfl
  right_inv f := by
    rcases f with ⟨⟨p,hp⟩,z,hz⟩
    rfl

theorem literalPositiveChord_count (A : V→V→Bool) (L : ℕ) :
    literalPositiveCount (Ω:=Unit) (fun f _=>positiveChordEmbeddingBool A L f) () =
      (Fintype.card (staticLabelledAlternatingFreshChord A L):ℝ) := by
  classical
  let : Fintype {f : PositiveChordVertex L↪V // positiveChordEmbeddingQuery A L f} := Subtype.fintype _
  rw [←Fintype.card_congr (positiveChordQuery_equiv_fresh A L)]
  have hEq : Fintype.card {f : PositiveChordVertex L↪V // positiveChordEmbeddingQuery A L f} =
      ((Finset.univ : Finset (PositiveChordVertex L↪V)).filter (fun f=>positiveChordEmbeddingQuery A L f)).card :=
    Fintype.card_of_subtype _ (fun _=>by simp)
  rw [hEq]
  unfold literalPositiveCount
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,positiveChordEmbeddingBool,decide_eq_true_eq]

end JSP960.BookPrivateCavity.SameM

