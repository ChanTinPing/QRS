module

public import SATReverseTowerBase
public import SATReverseTowerPairStep
public import SATReverseTowerStep
public import SATReversePairCensor
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {m n : ℕ}

theorem Censored.up {k : ℕ} {a : Socket m n} {b : Bool}
    (x y : SocketBit m n → BareShape k)
    {v : List RouteDigit} (h : Censored k v (x (a,b)) (y (a,b)))
    (ho : ∀ j,j≠(a,b)→x j=y j) :
    Censored (k+1) (slotTag a::pairSide b::v) (assemble x) (assemble y) := by
  generalize hx : x (a,b)=xx at h
  generalize hy : y (a,b)=yy at h
  cases h with
  | same =>
    have he : x=y := by
      funext j
      by_cases hj : j=(a,b)
      · rw [hj,hx,hy]
      exact ho j hj
    rw [he]
    exact .same _ _
  | @even l d _ _ _ hv he =>
    rw [← hx,← hy] at he
    exact Censored.even (k:=l) (d:=d+1) (by rw [List.length_cons,List.length_cons,hv]; omega)
      (evenMasked_step x y he ho)
  | @odd l d _ _ _ hv he =>
    rw [← hx,← hy] at he
    exact Censored.odd (k:=l) (d:=d+1) (by rw [List.length_cons,List.length_cons,hv]; omega)
      (oddMasked_step x y he ho)

def getPair {k : ℕ} (x : SocketBit m n→BareShape k) (a : Socket m n) : ShapesAt k :=
  (x (a,false),x (a,true))

theorem PairCensored.up {k : ℕ} {a : Socket m n}
    (x y : SocketBit m n → BareShape k)
    {v : List RouteDigit} (h : PairCensored k v (getPair x a) (getPair y a))
    (ho : ∀ j,j.1≠a→x j=y j) :
    Censored (k+1) (slotTag a::v) (assemble x) (assemble y) := by
  generalize hx : getPair x a=xx at h
  generalize hy : getPair y a=yy at h
  cases h with
  | same =>
    have he : x=y := by
      funext j
      by_cases hj : j.1=a
      · obtain ⟨b,c⟩:=j
        change b=a at hj
        subst b
        cases c
        · exact congrArg Prod.fst (hx.trans hy.symm)
        · exact congrArg Prod.snd (hx.trans hy.symm)
      exact ho j hj
    rw [he]
    exact .same _ _
  | all => exact .odd (k:=k) (d:=0) rfl (oddMasked_base x y ho)
  | @left v x₀ y₀ h z =>
    rw [← show x (a,false)=x₀ from congrArg Prod.fst hx,
      ← show y (a,false)=y₀ from congrArg Prod.fst hy] at h
    apply Censored.up x y h
    rintro ⟨b,c⟩ hbc
    by_cases hb : b=a
    · subst b
      cases c
      · exact (hbc rfl).elim
      · exact (congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm
    exact ho _ hb
  | @right v x₀ y₀ h z =>
    rw [← show x (a,true)=x₀ from congrArg Prod.snd hx,
      ← show y (a,true)=y₀ from congrArg Prod.snd hy] at h
    apply Censored.up x y h
    rintro ⟨b,c⟩ hbc
    by_cases hb : b=a
    · subst b
      cases c
      · exact (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm
      · exact (hbc rfl).elim
    exact ho _ hb

#print axioms PairCensored.up
end Response.SATModel.ReverseReport
