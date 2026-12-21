module

public import Response.Regular.DotOutsideAdjacentPair
public import Response.Regular.DotOutsideCondition
public import Mathlib.Data.List.Count
@[expose] public section

/-! Connect the physical finite interpolation's all-edge endpoint with the
probability of a proper colouring of the actual conjugated socket pairing. -/

open Finset Equiv Real Response.ER
noncomputable section
open scoped Classical
namespace Response.Regular.DotOuter

variable {N k : ℕ}

def legalPrefix (σ : SocketPerm N) (e : ℕ) (fit : 2*e ≤ N) (f : Fin N → Fin k) : Prop :=
  ∀ j : ℕ, (hj : j<e) →
    f (σ ⟨2*j,by omega⟩) ≠ f (σ ⟨2*j+1,by omega⟩)

theorem edgePrefix_initial (σ : SocketPerm N) (S : Solutions (Fin N) k)
    (e : ℕ) (fit : 2*e ≤ N) :
    edgePrefix σ (initial S) e =
      initial (S.filter (legalPrefix σ e fit)) := by
  induction e with
  | zero =>
    have h : S.filter (legalPrefix σ 0 fit) = S := by ext f; simp [legalPrefix]
    rw [edgePrefix,h]
  | succ e ih =>
    have old : 2*e ≤ N := by omega
    have step : 2*e+1<N := by omega
    rw [edgePrefix,edgeAt,dite_eq_left step,ih old,advance_edge]
    congr 1
    ext f
    simp only [addEdge,mem_filter,legalPrefix]
    constructor
    · rintro ⟨⟨mem,h⟩,last⟩
      refine ⟨mem,?_⟩
      intro j hj
      by_cases lt : j<e
      · exact h j lt
      · have eq : j=e := by omega
        subst j
        exact last
    · rintro ⟨mem,H⟩
      exact ⟨⟨mem,fun j hj => H j (by omega)⟩, H e (by omega)⟩

theorem lift_initial {V W : Type} (p : W → V) (onto : Function.Surjective p) (S : Solutions V k) :
    liftEnsemble p onto (initial S) = initial (S.map (liftColour p onto)) := by
  apply Ensemble.ext
  rfl

theorem full_program_indicator {V : Type} (p : Fin N → V) (onto : Function.Surjective p)
    [Fintype V] [DecidableEq V] (evenN : Even N) (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (m : ℕ) :
    killedPayoff σ hk a m (liftEnsemble p onto (initial (univ : Solutions V k))) (N/2) 0 =
      if ∃ χ : V → Fin k, fullPairConstraints evenN σ (χ ∘ p) then 1 else 0 := by
  have fit : 2*(N/2) ≤ N := by omega
  rw [lift_initial]
  simp only [killedPayoff,Nat.add_zero,ite_eq_left fit,stateOf,unaryPrefix,edgePrefix_initial _ _ _ fit]
  have h :
      ((univ : Solutions V k).map (liftColour p onto) |>
        Finset.filter (legalPrefix σ (N/2) fit)).Nonempty ↔
        ∃ χ : V → Fin k, fullPairConstraints evenN σ (χ ∘ p) := by
    constructor
    · rintro ⟨f,mem⟩
      obtain ⟨hmem,hval⟩ := mem_filter.mp mem
      obtain ⟨χ,_,rfl⟩ := mem_map.mp hmem
      refine ⟨χ,(fullPairConstraints_iff evenN σ (χ∘p)).mpr ?_⟩
      intro j hj
      exact hval j (by omega)
    · rintro ⟨χ,hfull⟩
      refine ⟨χ∘p, mem_filter.mpr ⟨mem_map.mpr ⟨χ,mem_univ _,rfl⟩,?_⟩⟩
      intro j hj
      exact (fullPairConstraints_iff evenN σ (χ∘p)).mp hfull j (by omega)
  unfold survival
  simp only [initial,survives,h]
  split <;> simp [zero_rpow (alpha_pos m).ne']

theorem regular_fibre_counts {V : Type} [DecidableEq V] [Fintype V]
    {d : ℕ} (e : Fin N ≃ V × Fin d) (v : V) :
    ((univ : Finset (Fin N)).toList.map (fun i => (e i).1)).count v = d := by
  let p : Fin N → V := fun i => (e i).1
  let f : Fin d ↪ Fin N := ⟨fun i => e.symm (v,i),by
    intro i j ij
    exact congrArg Prod.snd (e.symm.injective ij)⟩
  have img : (univ : Finset (Fin d)).map f = (univ : Finset (Fin N)).filter (fun i => p i=v) := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      change (e (e.symm (v,j))).1 = v
      rw [e.apply_symm_apply]
    · intro hi
      refine ⟨(e i).2,?_⟩
      apply e.injective
      change e (e.symm (v,(e i).2)) = e i
      rw [e.apply_symm_apply]
      exact Prod.ext hi.symm rfl
  change ((univ : Finset (Fin N)).toList.map p).count v = d
  simp only [List.count,List.countP_map,Function.comp_def]
  have hBool : (fun i => p i == v) = (fun i => decide (p i=v)) := by
    funext i
    by_cases h : p i=v <;> simp [h]
  rw [hBool]
  rw [←(nodup_toList (univ : Finset (Fin N))).card_eq_countP, toList_toFinset,←img,
    card_map,card_univ,Fintype.card_fin]

#print axioms full_program_indicator
#print axioms regular_fibre_counts

def socketCoordinates (n d : ℕ) : Fin (n*d) ≃ socket n d :=
  Fintype.equivOfCardEq (by simp [socket])

def chosenAdjacent {n d : ℕ} (he : Even (n*d)) (s : socket n d) : socket n d :=
  socketCoordinates n d (adjacentPair he ((socketCoordinates n d).symm s))

theorem chosenAdjacent_involutive {n d : ℕ} (he : Even (n*d)) :
    Function.Involutive (chosenAdjacent he) := by
  intro s
  simp [chosenAdjacent, adjacentPair_involutive he _]

theorem chosenAdjacent_free {n d : ℕ} (he : Even (n*d)) (s : socket n d) :
    chosenAdjacent he s ≠ s := by
  intro eq
  have h := congrArg (socketCoordinates n d).symm eq
  exact adjacentPair_fixedFree he _ (by simpa [chosenAdjacent] using h)

def vertexOf {n d : ℕ} (i : Fin (n*d)) : Fin n := (socketCoordinates n d i).1

theorem vertexOf_surj {n d : ℕ} (hd : 0 < d) :
    Function.Surjective (vertexOf (n:=n) (d:=d)) := by
  intro v
  exact ⟨(socketCoordinates n d).symm (v,⟨0,hd⟩),by simp [vertexOf]⟩

theorem probabilityPay_eq_pairingColourMass {n d k : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (a : UnitInterval) (m : ℕ) (he : Even (n*d)) :
    probabilityPay hk a (liftEnsemble (vertexOf (n:=n) (d:=d)) (vertexOf_surj hd) (initial univ))
      m ((n*d)/2) 0 = pairingColourMass k (chosenAdjacent he) := by
  let e := socketCoordinates n d
  have hconj (σ : SocketPerm (n*d)) (i : Fin (n*d)) :
      mate (chosenAdjacent he) (e.permCongr σ) (e (σ i)) =
        e (σ (adjacentPair he i)) := by
    simp [mate, chosenAdjacent,e,Equiv.permCongr_def]
  have exactColour (σ : SocketPerm (n*d)) :
      mateHasColouring k (mate (chosenAdjacent he) (e.permCongr σ)) ↔
        ∃ χ : Fin n → Fin k, fullPairConstraints he σ (χ ∘ vertexOf) := by
    constructor
    · rintro ⟨χ,hχ⟩
      refine ⟨χ,fun i => ?_⟩
      have H := hχ (e (σ i))
      rw [hconj] at H
      exact H
    · rintro ⟨χ,hχ⟩
      refine ⟨χ,fun s => ?_⟩
      let i := σ.symm (e.symm s)
      have hs : e (σ i) = s := by simp [i]
      rw [←hs,hconj]
      exact hχ i
  unfold probabilityPay totalPay pairingColourMass
  rw [←Fintype.card_congr e.permCongr, ←Equiv.sum_comp e.permCongr
    (fun σ => if mateHasColouring k (mate (chosenAdjacent he) σ) then (1:ℝ) else 0)]
  congr 1
  exact sum_congr rfl fun σ _ => by
    rw [exactColour σ]
    have W := full_program_indicator (vertexOf (n:=n) (d:=d)) (vertexOf_surj hd) he σ hk a m
    split_ifs with h <;> simpa [h] using W

theorem cdf_le_literal_probability {n d k : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (a : UnitInterval) (m : ℕ) (he : Even (n*d)) :
    cdf d k n ≤ probabilityPay hk a (liftEnsemble (vertexOf (n:=n) (d:=d)) (vertexOf_surj hd) (initial univ))
      m ((n*d)/2) 0 / pairingSimpleMass (chosenAdjacent he) := by
  rw [probabilityPay_eq_pairingColourMass hk hd a m he]
  exact cdf_le_pairing (chosenAdjacent_involutive he) (chosenAdjacent_free he)

#print axioms cdf_le_literal_probability

end Response.Regular.DotOuter

