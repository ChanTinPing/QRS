module


public import BookPrivateCavitySameMStaticPositiveAttach
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

def radialPathRank (s i : ℕ) : ℕ := if i≤s then s-i else i

theorem radialPathRank_adjacent_unique (s i x y : ℕ)
    (hx : x+1=i ∨ i+1=x) (hy : y+1=i ∨ i+1=y)
    (hx' : radialPathRank s x < radialPathRank s i)
    (hy' : radialPathRank s y < radialPathRank s i) :
    x=y := by
  unfold radialPathRank at hx' hy'
  split at hx' <;> split at hx' <;> split at hy' <;> omega

theorem radialPathRank_positive (s i : ℕ) (h : i≠s) : 0<radialPathRank s i := by
  unfold radialPathRank
  split <;> omega

theorem radialPathRank_injective (s : ℕ) : Function.Injective (radialPathRank s) := by
  intro x y h
  unfold radialPathRank at h
  split at h <;> split at h <;> omega

def positivePathTemplateAdj {L : ℕ} : (Bool⊕Fin (L+1))→(Bool⊕Fin (L+1))→Prop
  | .inl _, .inl _ => False
  | .inl b, .inr i => alternatingPathSide i=b
  | .inr i, .inl b => alternatingPathSide i=b
  | .inr i, .inr j => i.val+1=j.val ∨ j.val+1=i.val

def positivePathRank {L : ℕ} (a : Bool⊕Fin (L+1)) : (Bool⊕Fin (L+1))→ℕ :=
  match a with
  | .inl b => fun z => match z with
    | .inl c => if b=c then 0 else 1
    | .inr i => i.val+2
  | .inr s => fun z => match z with
    | .inl c => if c then 1 else 2
    | .inr i => if i=s then 0 else 2+radialPathRank s.val i.val

theorem positivePathRank_at_start {L : ℕ} (a : Bool⊕Fin (L+1)) : positivePathRank a a=0 := by
  cases a <;> simp [positivePathRank]

theorem positivePathRank_injective {L : ℕ} (a : Bool⊕Fin (L+1)) :
    Function.Injective (positivePathRank a) := by
  intro u v h
  cases a with
  | inl a =>
    cases u <;> cases v <;> simp [positivePathRank] at h
    · rename_i b c
      cases a <;> cases b <;> cases c <;> simp_all
    · split at h <;> omega
    · split at h <;> omega
    · simp [Fin.ext h]
  | inr a =>
    cases u <;> cases v <;> simp [positivePathRank] at h
    · rename_i b c
      cases b <;> cases c <;> simp_all
    · rename_i b i
      by_cases hi : i=a
      · subst i; cases b <;> simp at h
      · have hr := radialPathRank_positive a.val i.val (fun he=>hi (Fin.ext he))
        rw [ite_eq_right hi] at h
        cases b <;> simp at h <;> omega
    · rename_i i b
      by_cases hi : i=a
      · subst i; cases b <;> simp at h
      · have hr := radialPathRank_positive a.val i.val (fun he=>hi (Fin.ext he))
        rw [ite_eq_right hi] at h
        cases b <;> simp at h <;> omega
    · rename_i i j
      by_cases hi : i=a <;> by_cases hj : j=a
      · simp [hi,hj]
      · simp [hi,hj] at h; omega
      · simp [hi,hj] at h
      · simp only [hi,hj,ite_false,Nat.add_left_cancel_iff] at h
        exact congrArg Sum.inr (Fin.ext (radialPathRank_injective _ h))

theorem actualPathEarlier_tip_unique {L : ℕ} (a v : Bool⊕Fin (L+1)) (x y : Fin (L+1))
    (hx : positivePathTemplateAdj (.inr x) v) (hy : positivePathTemplateAdj (.inr y) v)
    (hx' : positivePathRank a (.inr x)<positivePathRank a v)
    (hy' : positivePathRank a (.inr y)<positivePathRank a v) : x=y := by
  cases a with
  | inl b =>
    cases v with
    | inl c => simp only [positivePathRank] at hx'; split at hx' <;> omega
    | inr v =>
      simp only [positivePathRank] at hx' hy'
      change x.val+1=v.val ∨ v.val+1=x.val at hx
      change y.val+1=v.val ∨ v.val+1=y.val at hy
      exact Fin.ext (by omega)
  | inr s =>
    cases v with
    | inl c =>
      have hCap : ∀ z : Fin (L+1), positivePathRank (.inr s) (.inr z) <
          positivePathRank (.inr s) (.inl c) → z=s := by
        intro z hz
        by_contra hne
        have hr := radialPathRank_positive s.val z.val (fun h=>hne (Fin.ext h))
        simp [positivePathRank,hne] at hz
        split at hz <;> omega
      exact (hCap x hx').trans (hCap y hy').symm
    | inr v =>
      have hv : v≠s := by
        intro hh
        subst v
        simp [positivePathRank] at hx'
      have hImp (z : Fin (L+1)) (hz : positivePathRank (.inr s) (.inr z) <
          positivePathRank (.inr s) (.inr v)) : radialPathRank s.val z.val < radialPathRank s.val v.val := by
        by_cases H : z=s
        · simpa [H,radialPathRank] using radialPathRank_positive s.val v.val (fun h=>hv (Fin.ext h))
        · simp [positivePathRank,H,hv] at hz
          exact hz
      exact Fin.ext (radialPathRank_adjacent_unique _ _ _ _ hx hy (hImp _ hx') (hImp _ hy'))

theorem positivePathRank_earlier_card {L : ℕ} (a v : Bool⊕Fin (L+1)) :
    let E : Finset (Bool⊕Fin (L+1)) := by
      classical
      exact Finset.univ.filter (fun x=>positivePathTemplateAdj x v ∧ positivePathRank a x<positivePathRank a v)
    E.card≤2 := by
  classical
  dsimp only
  let E : Finset (Bool⊕Fin (L+1)) :=
    Finset.univ.filter (fun x=>positivePathTemplateAdj x v ∧ positivePathRank a x<positivePathRank a v)
  have h := Finset.card_le_card_of_injOn (s:=E) (t:=(Finset.univ : Finset Bool))
    (fun x : Bool⊕Fin (L+1)=>match x with | .inl _=>true | .inr _=>false)
    (fun _ _=>Finset.mem_univ _) ?_
  · simpa using h
  · intro x hx y hy hxy
    obtain ⟨hxAdj,hxOrd⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyAdj,hyOrd⟩ := (Finset.mem_filter.mp hy).2
    cases x <;> cases y <;> simp only at hxy
    · rename_i b c
      cases v with
      | inl => exact False.elim hxAdj
      | inr i =>
        change alternatingPathSide i=b at hxAdj
        change alternatingPathSide i=c at hyAdj
        exact congrArg Sum.inl (hxAdj.symm.trans hyAdj)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (actualPathEarlier_tip_unique a v _ _ hxAdj hyAdj hxOrd hyOrd)

end JSP960.BookPrivateCavity.SameM

