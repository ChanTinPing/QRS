module

public import SATReverseClauseLift
@[expose] public section

/-! The path code is defined by a rank in the original ordered word.
The variable recursion uses one of two compressed arms. They agree
because deleting the exiting socket preserves the order of each arm. -/
noncomputable section
open scoped Classical
open Finset Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {m n : ℕ}

private theorem bool_tag {a b c : Bool} (h : decide (a=c)=decide (b=c)) : a=b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem backTag_rank (sign : Fin n → Bool) (j : Fin n) (e : Fin m → Fin n) (he : StrictMono e)
    (s : Bool) (hr : ∀ k,(∃ l,e l=k) ↔ k≠j ∧ sign k=s)
    (i : Fin m) : backTag false sign (e i) j = (decide (s=sign j),i.val) := by
  let arm : Fin n → Bool := fun l=> decide (sign l=sign j)
  have hs (l : Fin m) := (hr (e l)).mp ⟨l,rfl⟩
  have hi : arm (e i) = decide (s=sign j) := by simp only [arm,(hs i).2]
  refine Prod.ext hi ?_
  change (portBefore arm j (e i)).card=i.val
  have ha : portBefore arm j (e i) = (Iio i).image e := by
    ext k
    rw [portBefore,mem_filter,mem_image]
    constructor
    · rintro ⟨_,hk,heq,hlt⟩
      have hsk : sign k=s := by
        rw [hi] at heq
        unfold arm at heq
        exact bool_tag heq
      obtain ⟨l,rfl⟩:=(hr k).mpr ⟨hk,hsk⟩
      exact ⟨l,mem_Iio.mpr (he.lt_iff_lt.mp hlt),rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨mem_univ _,(hs l).1,by simp only [arm,(hs i).2,(hs l).2],he (mem_Iio.mp hl)⟩
  rw [ha,card_image_of_injective _ he.injective,Fin.card_Iio]

def JoinedSigns (m n : ℕ) (sign : Fin (m+n)→Bool) : Prop :=
  (∀ i : Fin m,sign (Fin.castAdd n i)=false) ∧ (∀ i : Fin n,sign (Fin.natAdd m i)=true)

theorem JoinedSigns.right {sign : Fin (m+n)→Bool} (h : JoinedSigns m n sign) (k : Fin (m+n)) :
    (∃ i : Fin n,Fin.natAdd m i=k) ↔ sign k=true := by
  constructor
  · rintro ⟨i,rfl⟩
    exact h.2 i
  · refine Fin.addCases ?_ ?_ k
    · intro i hi
      rw [h.1] at hi
      contradiction
    · exact fun i _=>⟨i,rfl⟩

theorem JoinedSigns.left {sign : Fin (m+n)→Bool} (h : JoinedSigns m n sign) (k : Fin (m+n)) :
    (∃ i : Fin m,Fin.castAdd n i=k) ↔ sign k=false := by
  constructor
  · rintro ⟨i,rfl⟩
    exact h.1 i
  · refine Fin.addCases ?_ ?_ k
    · exact fun i _=>⟨i,rfl⟩
    · intro i hi
      rw [h.2] at hi
      contradiction

theorem drop_range {p : ℕ} (sign : Fin n→Bool) (s : Bool) (e : Fin (p+1)→Fin n)
    (he : Function.Injective e) (hr : ∀ k,(∃ l,e l=k) ↔ sign k=s) (j : Fin (p+1)) (k : Fin n) :
    (∃ l,(e ∘ j.succAbove) l=k) ↔ k≠e j ∧ sign k=s := by
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨fun h=>Fin.succAbove_ne j l (he h),(hr _).mp ⟨_,rfl⟩⟩
  · rintro ⟨hn,hk⟩
    obtain ⟨u,rfl⟩:=(hr k).mpr hk
    obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq (fun h=>hn (congrArg e h))
    exact ⟨l,rfl⟩

#print axioms backTag_rank
end Response.SATModel.ReverseReport
