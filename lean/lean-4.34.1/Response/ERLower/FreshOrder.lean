module

public import Response.ERLower.CanonicalDeck
public import Response.SATGraph.Outward
@[expose] public section

/-! An outward addition has precisely the inventory obtained by
appending one ordinary reversal request per new physical slot.
The proof uses a true ordered injection, not a heuristic
same-colour census after adding vertices. -/
open scoped Classical
open Finset Fintype Equiv Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing Sum

variable {A S I J : Type} {rev : A → A} {w : S → A} {r : I → A} {v : J → A}
  (hr : Function.Involutive rev) (d : BlankOrder rev w r)
  (a : (sewBlank hr d).Attachment v)

def freshSockets : (I ⊕ J) × Bool → S ⊕ J
  | (inl i,b) => inl (d.old (i,b))
  | (inr j,false) => inr j
  | (inr j,true) => inl (a.old j)

theorem fresh_distinct : Function.Injective (freshSockets hr d a) := by
  have free (j : J) (z : I×Bool) : d.old z≠a.old j :=
    ((Pairing.blank rev w).sew_hole d hr _ |>.mp (a.unused j)).2 z
  rintro ⟨i|j,b⟩ ⟨i'|j',b'⟩ h
  · cases d.inj (Sum.inl.inj h); rfl
  · cases b'
    · cases h
    · exact False.elim (free _ _ (Sum.inl.inj h))
  · cases b
    · cases h
    · exact False.elim (free _ _ (Sum.inl.inj h.symm))
  · cases b <;> cases b'
    · cases Sum.inr.inj h; rfl
    · cases h
    · cases h
    · cases a.inj (Sum.inl.inj h); rfl

def freshOrder : BlankOrder rev (Sum.elim w v) (Sum.elim r v) where
  old := freshSockets hr d a
  inj := fresh_distinct hr d a
  unused _ _ h := h
  label := by
    rintro ⟨i|j,b⟩
    · exact d.label (i,b)
    · cases b
      · exact (hr (v j)).symm
      · exact a.label j

theorem fresh_graph :
    sewBlank hr (freshOrder hr d a)=(sewBlank hr d).attach a hr := by
  apply Pairing.ext
  rintro (x|j) (y|k)
  · change (False ∨ ∃ u b,freshSockets hr d a (u,b)=inl x ∧ freshSockets hr d a (u,!b)=inl y) ↔
      (False ∨ ∃ i b,d.old (i,b)=x ∧ d.old (i,!b)=y)
    simp only [false_or]
    constructor
    · rintro ⟨(i|j),b,hx,hy⟩
      · exact ⟨i,b,Sum.inl.inj hx,Sum.inl.inj hy⟩
      · cases b
        · cases hx
        · cases hy
    · rintro ⟨i,b,hx,hy⟩
      exact ⟨inl i,b,congrArg inl hx,congrArg inl hy⟩
  · change (False ∨ ∃ u b,freshSockets hr d a (u,b)=inl x ∧ freshSockets hr d a (u,!b)=inr k) ↔ a.old k=x
    simp only [false_or]
    constructor
    · rintro ⟨(i|j),b,hx,hy⟩
      · cases hy
      · cases b
        · cases hx
        · have e : j=k := Sum.inr.inj hy
          subst j
          exact Sum.inl.inj hx
    · intro h
      exact ⟨inr k,true,congrArg inl h,rfl⟩
  · change (False ∨ ∃ u b,freshSockets hr d a (u,b)=inr j ∧ freshSockets hr d a (u,!b)=inl y) ↔ a.old j=y
    simp only [false_or]
    constructor
    · rintro ⟨(i|k),b,hx,hy⟩
      · cases hx
      · cases b
        · have e : k=j := Sum.inr.inj hx
          subst k
          exact Sum.inl.inj hy
        · cases hx
    · intro h
      exact ⟨inr j,false,rfl,congrArg inl h⟩
  · change (False ∨ ∃ u b,freshSockets hr d a (u,b)=inr j ∧ freshSockets hr d a (u,!b)=inr k) ↔ False
    simp only [false_or]
    constructor
    · rintro ⟨(i|l),b,hx,hy⟩
      · cases hx
      · cases b
        · cases hy
        · cases hx
    · exact False.elim

variable [Fintype A] [Fintype S] [Fintype I] [Fintype J]

def freshStock : A→ℕ := (sewBlank hr (freshOrder hr d a)).stock

theorem stock_fresh_eq :
    (fun s => demand rev v s+freshStock hr d a s)=(sewBlank hr d).stock := by
  unfold freshStock
  rw [fresh_graph]
  exact funext ((sewBlank hr d).stock_attach a hr)

theorem fresh_open_price
    {r₀ c : ℝ} (hc : 0≤c) (fit : ∀ j,
      (freshStock hr d a (v j):ℝ)+Fintype.card J≤
      Fintype.card {x // Sum.elim w v x=v j}*r₀)
    (f : Pairing rev (Sum.elim w v)→ℝ)
    (short : ∀ P Q, f P≤f Q+Response.Observation.distance id c P.incidence Q.incidence) :
    letI : Nonempty (BlankOrder rev (Sum.elim w v) (Sum.elim r v)) :=
      ⟨freshOrder hr d a⟩
    avg (uniform (Pool rev w (sewBlank hr d).stock)) (fun P =>
      letI : Nonempty (Attachment P.val v) := (P.val.has_attachment _).mpr (fun s => by
        rw [P.property,← stock_fresh_eq hr d a]
        exact Nat.le_add_right _ _)
      avg (uniform (Attachment P.val v)) (fun x => f (P.val.attach x hr))) ≤
    avg (uniform (BlankOrder rev (Sum.elim w v) (Sum.elim r v)))
        (fun D => f (sewBlank hr D)) + Fintype.card J*r₀*(Fintype.card J*(8*c)) := by
  letI : Nonempty (BlankOrder rev (Sum.elim w v) (Sum.elim r v)) := ⟨freshOrder hr d a⟩
  let k := freshStock hr d a
  have e := stock_fresh_eq hr d a
  letI : Nonempty (Pool rev w (fun s => demand rev v s+k s)) := ⟨⟨sewBlank hr d,e.symm⟩⟩
  letI : Nonempty (Pool rev (Sum.elim w v) k) := ⟨⟨sewBlank hr (freshOrder hr d a),rfl⟩⟩
  have h := Pairing.Fresh.add_cost (k:=k) (w:=w) v hr fit hc short
  have hs : avg (uniform (BlankOrder rev (Sum.elim w v) (Sum.elim r v))) (fun D => f (sewBlank hr D)) =
      avg (uniform (Pool rev (Sum.elim w v) k)) (fun P => f P.val) :=
    uniform_sewBlank hr (freshOrder hr d a) (fun P => f P.val)
  rw [← hs] at h
  refine le_trans (le_of_eq ?_) h
  let K : Pool rev w (sewBlank hr d).stock ≃ Pool rev w (fun s => demand rev v s+k s) :=
    Equiv.subtypeEquivProp (congrArg (fun v : A→ℕ => fun P : Pairing rev w => P.stock=v) e.symm)
  unfold avg
  conv_rhs => rw [← Equiv.sum_comp K]
  apply Finset.sum_congr rfl
  intro P _
  simp only [uniform,← card_congr K]
  rfl

end Response.ERLower

#print axioms Response.ERLower.fresh_open_price
