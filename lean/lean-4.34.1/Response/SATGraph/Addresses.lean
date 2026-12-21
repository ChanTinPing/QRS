module

public import Response.SATGraph.Roles
@[expose] public section

/-!
# Moving one active role against an ambient pin address space

At every size the addresses have the same finite alphabet. A query to
an inactive position returns a fixed zero. On moving a new-block trial
back to the full array only queries to its own position can differ.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

variable {X Y D J I : Type} {n t : ℕ}


def locate {N n : ℕ} (h : n ≤ N) : Fin n ↪ Fin N where
  toFun i := ⟨N-n+i.val,by omega⟩
  inj' := by intro i j he; apply Fin.ext; have hh := congrArg Fin.val he; dsimp at hh; omega

theorem locate_next {N : ℕ} (ho : n ≤ N) (hn : n+1 ≤ N) (i : Fin n) :
    locate ho i = locate hn i.succ := by
  apply Fin.ext
  change N-n+i.val = N-(n+1)+(i.val+1)
  omega

variable {Γ : Type} (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ)
    (coh : ∀ j, loc j = next j.succ)

def moveAddr (i : Fin (n+1)) : Equiv.Perm (Γ × I) :=
  Equiv.prodCongr (Equiv.swap (next 0) (next i)) (Equiv.refl _)

theorem move_loc (i k : Fin (n+1)) :
    Equiv.swap (next 0) (next i) (next k) = next (shift i k) := by
  by_cases h : k = 0
  · simp [shift,h]
  by_cases e : k = i
  · simp [shift,e]
  rw [Equiv.swap_apply_of_ne_of_ne (fun a => h (next.injective a))
    (fun a => e (next.injective a)),shift,Equiv.swap_apply_of_ne_of_ne h e]

variable (probe : I → X → Prop)

def check (a : Γ × I) (z : Fin n → X) : Bool :=
  decide (∃ j, loc j = a.1 ∧ probe a.2 (z j))

theorem check_here (z : Fin n → X) (i : Fin n) (x : I) :
    check loc probe (loc i,x) z = decide (probe x (z i)) := by
  simp [check,loc.injective.eq_iff]

include coh in
theorem check_old (i : Fin (n+1)) (a : Γ × I) (w : Fin (n+1) → X)
    (h : a.1 ≠ next i) :
    check loc probe ((moveAddr next i).symm a) (take i w) = check next probe a w := by
  have hw (j : Fin n) :
      loc j = ((moveAddr next i).symm a).1 ↔ next (skip i j) = a.1 := by
    change loc j = (Equiv.swap (next 0) (next i)).symm a.1 ↔ _
    rw [Equiv.eq_symm_apply,coh,move_loc]
    rfl
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j,e,x⟩
    exact ⟨_,(hw j).mp e,x⟩
  · rintro ⟨k,e,x⟩
    rcases split_at i k with rfl|⟨j,rfl⟩
    · exact (h e.symm).elim
    exact ⟨j,(hw j).mpr e,x⟩

def carrier (g : Γ) : Fin (n+1) :=
  if h : ∃ i, next i = g then Classical.choose h else 0

theorem carrier_eq (i : Fin (n+1)) : carrier next (next i) = i := by
  have e : ∃ j, next j = next i := ⟨i,rfl⟩
  rw [carrier,dite_eq_left e]
  exact next.injective (Classical.choose_spec e)

abbrev Label (D J : Type) (n t : ℕ) := (Fin n → D) × Window.Transcript J t
abbrev Bits (D J : Type) (n t : ℕ) := (Fin n × D) ⊕ (Fin t × J) ⊕ Fin t

def encode (v : Label D J n t) : Bits D J n t → Bool :=
  Sum.elim (fun z => decide (v.1 z.1 = z.2))
    (Sum.elim (fun a => decide ((v.2 a.1).1 = a.2)) (fun i => (v.2 i).2))

theorem encode_inj : Function.Injective (encode (D:=D) (J:=J) (n:=n) (t:=t)) := by
  intro u v he
  apply Prod.ext
  · funext i
    have e := congrFun he (Sum.inl (i,v.1 i))
    simpa [encode] using e
  · funext i
    apply Prod.ext
    · have e := congrFun he (Sum.inr (Sum.inl (i,(v.2 i).1)))
      simpa [encode] using e
    exact congrFun he (Sum.inr (Sum.inr i))

def send (i : Fin (n+1)) (v : D × Label D (Γ × I) n t) : Bits D (Γ × I) (n+1) t → Bool :=
  encode (expand i v.1 v.2.1,fun j => (moveAddr next i (v.2.2 j).1,(v.2.2 j).2))

theorem send_inj (i : Fin (n+1)) :
    Function.Injective (send (D:=D) (I:=I) (t:=t) next i) := by
  intro v u he
  have h := encode_inj he
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  · simpa using congrFun h₁ i
  apply Prod.ext
  · funext j
    simpa using congrFun h₁ (skip i j)
  funext j
  have h₃ := congrArg Prod.snd (congrFun h₂ j)
  exact Prod.ext ((moveAddr next i).injective (congrArg Prod.fst (congrFun h₂ j))) h₃

def visible (tag : X → D) (w : (Fin n → X) × (Fin t → Γ × I)) : Label D (Γ × I) n t :=
  (tag ∘ w.1, replies (fun j => check loc probe j w.1) w.2)

include coh in
theorem diff_mask (tag : X → D) (w : (Fin (n+1) → X) × (Fin t → Γ × I)) :
    Mask (n+1) t (fun i => send next i
      (tag (w.1 i), visible loc probe tag (slice (moveAddr next) w i)))
      (encode (visible next probe tag w)) := by
  let keys : Fin t → Bits D (Γ × I) (n+1) t := fun j => Sum.inr (Sum.inr j)
  let who : Bits D (Γ × I) (n+1) t → Fin (n+1) :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => carrier next (w.2 j).1))
  refine ⟨univ.image keys,card_image_le.trans (by simp),who,?_⟩
  rintro i (k|k|j) h
  · have h' : expand i (tag (w.1 i)) (tag ∘ take i w.1) = tag ∘ w.1 :=
      restore i (tag ∘ w.1)
    exact (h (by simp only [send,encode,visible,slice,Sum.elim_inl,h']; exact decide_eq_decide.mpr Iff.rfl)).elim
  · exact (h (by simp [send,encode,visible,slice,replies]; exact decide_eq_decide.mpr Iff.rfl)).elim
  · have eq : (w.2 j).1 = next i := by
      by_contra hh
      exact h (check_old loc next coh probe i (w.2 j) w.1 hh)
    refine ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    change carrier next (w.2 j).1 = _
    rw [eq,carrier_eq]

end Response.SATGraph.Slate
