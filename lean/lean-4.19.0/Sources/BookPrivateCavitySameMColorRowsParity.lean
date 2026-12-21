module

public import BookPrivateCavitySameMColorRowsEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

def boolNat (b : Bool) : ℕ := if b then 1 else 0

def commonRootDegree (l r : V→Bool) : ℕ := ∑ x,boolNat (l x && r x)

def exclusiveRootWeight (l r : V→Bool) (x : V) : ℕ := boolNat (l x && !r x)

def exclusiveRootCount (comp : V→I) (l r : V→Bool) (i : I) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => comp x=i), exclusiveRootWeight l r x

theorem switchedLeft_degree (comp : V→I) (l r : V→Bool) (s : I→Bool) :
    (∑ x,boolNat (switchedLeft l r (s ∘ comp) x)) =
      commonRootDegree l r + rootDegreeAfterFlip (exclusiveRootCount comp l r)
        (exclusiveRootCount comp r l) s := by
  have hp (x : V) :
      boolNat (switchedLeft l r (s ∘ comp) x) =
        boolNat (l x && r x) + (if s (comp x) then exclusiveRootWeight l r x else exclusiveRootWeight r l x) := by
    rcases Bool.eq_false_or_eq_true (l x) with hl|hl <;>
      rcases Bool.eq_false_or_eq_true (r x) with hr|hr <;>
      rcases Bool.eq_false_or_eq_true (s (comp x)) with hs|hs <;>
      simp [hl,hr,hs,boolNat,switchedLeft,exclusiveRootWeight]
  simp_rw [hp, Finset.sum_add_distrib]
  unfold commonRootDegree rootDegreeAfterFlip exclusiveRootCount
  congr 1
  rw [←Finset.sum_fiberwise (s:=Finset.univ) (g:=comp)] 
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by
    have he : comp x=i := (Finset.mem_filter.mp hx).2
    rw [he])]
  by_cases hs : s i = true <;> simp [hs]

theorem switchedRight_degree (comp : V→I) (l r : V→Bool) (s : I→Bool) :
    (∑ x,boolNat (switchedRight l r (s ∘ comp) x)) =
      commonRootDegree l r + rootDegreeAfterFlip (exclusiveRootCount comp r l)
        (exclusiveRootCount comp l r) s := by
  have h : commonRootDegree l r=commonRootDegree r l := by simp [commonRootDegree,Bool.and_comm]
  rw [h]
  exact switchedLeft_degree comp r l s

theorem switchedLeft_baseline (comp : V→I) (l r : V→Bool) :
    (∑ x,boolNat (l x)) = commonRootDegree l r + ∑ i,exclusiveRootCount comp l r i := by
  simpa [switchedLeft,Function.comp,rootDegreeAfterFlip] using
    switchedLeft_degree comp l r (fun _ => true)

theorem switchedRight_baseline (comp : V→I) (l r : V→Bool) :
    (∑ x,boolNat (r x)) = commonRootDegree l r + ∑ i,exclusiveRootCount comp r l i := by
  simpa [switchedRight,Function.comp,rootDegreeAfterFlip] using
    switchedRight_degree comp l r (fun _ => true)

def rowParityRelative (l r l' r' : V→Bool) (k₁ k₂ : ℕ) (b : Bool) : Prop :=
  (-1:ℝ)^(k₁+(∑ x,boolNat (l' x)))=(-1:ℝ)^(k₁+(∑ x,boolNat (l x)))*boolSign b ∧
  (-1:ℝ)^(k₂+(∑ x,boolNat (r' x)))=(-1:ℝ)^(k₂+(∑ x,boolNat (r x)))*boolSign b

theorem switchedRows_parity_iff (comp : V→I) (l r : V→Bool) (s : I→Bool)
    (k₁ k₂ : ℕ) (b : Bool) :
    rowParityRelative l r (switchedLeft l r (s ∘ comp)) (switchedRight l r (s ∘ comp)) k₁ k₂ b ↔
      colorChar (oddComponents (exclusiveRootCount comp l r) (exclusiveRootCount comp r l)) s=boolSign b := by
  unfold rowParityRelative
  rw [switchedLeft_degree,switchedRight_degree,switchedLeft_baseline comp l r,switchedRight_baseline comp l r]
  simp only [←Nat.add_assoc]
  exact rootDegreeAfterFlip_parities _ _ s _ _ b

def parityComponentOrientationEquiv (A : V→V→Bool) (l r : V→Bool)
    (h0 : rowOK A l r) (comp : V→I) (rep : I→V)
    (hrep : ∀ i,comp (rep i)=i ∧ l (rep i)≠r (rep i))
    (hpath : ∀ x,l x≠r x → Relation.ReflTransGen (exclusiveEdge A l r) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → l x≠r x → l y≠r y → comp x=comp y)
    (k₁ k₂ : ℕ) (b : Bool) :
    { s : I→Bool // colorChar (oddComponents (exclusiveRootCount comp l r) (exclusiveRootCount comp r l)) s=boolSign b }
      ≃ { p : legalRowFiber A l r // rowParityRelative l r p.1.1 p.1.2 k₁ k₂ b } :=
  (componentOrientationEquiv A l r h0 comp rep hrep hpath hcomp).subtypeEquiv
     (fun s => (switchedRows_parity_iff comp l r s k₁ k₂ b).symm)

omit [Fintype I] [DecidableEq I] in
theorem switchedRows_total (l r sw : V→Bool) :
    (∑ x,boolNat (switchedLeft l r sw x)) + (∑ x,boolNat (switchedRight l r sw x)) =
      (∑ x,boolNat (l x)) + (∑ x,boolNat (r x)) := by
  rw [←Finset.sum_add_distrib (s:=(Finset.univ : Finset V)),←Finset.sum_add_distrib (s:=(Finset.univ : Finset V))]
  exact Finset.sum_congr rfl (fun x _ => switch_keeps_tip_sum l r sw x)

end JSP960.BookPrivateCavity.SameM
