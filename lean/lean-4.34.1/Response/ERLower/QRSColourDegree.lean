module

public import Response.ERLower.QRSColourPhysical
public import Response.ERLower.QRSColourVariation
public import Response.ERLower.ChannelSlots
@[expose] public section

/-! The marked derivative for the actual degree-conditioned colouring
star, including its full likelihood normalization. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {I : Type} [Fintype I] {k : ℕ}

def oldWord {n : ℕ} (p : I → Letter k) (y : Fin n → I) :=
  List.ofFn (fun i => p (y i))

def degreeRead {n : ℕ} (p p₀ : I → Letter k) (x : Fin n → I) :=
  entropyMass (Channel.Z (oldWord p x)/Channel.Z (oldWord p₀ x))

def degreeStar (n : ℕ) (p p₀ : I → Letter k) (v : I → ℝ) :=
  ∑ x : Fin n → I,(∏ i,v (x i))*degreeRead p p₀ x

def degreeOut {n : ℕ} (p : I → Letter k) (y : Fin n → I) (a : Fin k) :=
  normalizedLetter (oldWord p y) (some a)

def degreeWeight {n : ℕ} (p p₀ : I → Letter k) (v : I → ℝ) (y : Fin n → I) :=
  (∏ i,v (y i))*(Channel.Z (oldWord p y)/Channel.Z (oldWord p₀ y))

omit [Fintype I] in
private theorem put_word {n : ℕ} (p : I → Letter k)
    (s : Fin (n+1)) (a : I) (y : Fin n → I) :
    Channel.Z (oldWord p (@Fin.insertNth n (fun _ => I) s a y)) =
      Channel.Z (p a::oldWord p y) := by
  unfold oldWord Channel.Z
  rw [E_move_index _ s]
  simp [Function.comp_def]

theorem actual_regular_star_variation {n : ℕ}
    (p p₀ : I → Letter k) (v c u : I → ℝ) (q : (Fin n → I) → ℝ)
    (hu : ∀ i a,(p₀ i).p a=u i)
    (hq : ∀ y a,normalizedLetter (oldWord p₀ y) (some a)=q y)
    (hb : Balanced c u (fun i => (p i).p)) :
    HasDerivAt (fun t : ℝ => degreeStar (n+1) p p₀ (fun i => v i+t*c i))
      ((n+1:ℝ)*mixedEnergy k c u (fun i => (p i).p)
        (degreeWeight p p₀ v) q (degreeOut p)) 0 := by
  have H := finite_iid_mark_derivative (S:=Fin (n+1)) v c (degreeRead p p₀)
  unfold degreeStar
  convert H using 1
  · funext t
    apply sum_congr (by ext; simp)
    intro x _
    congr 1
  symm
  simp only [Finset.sum_mul]
  rw [sum_comm]
  have hm (s : Fin (n+1)) :
    (∑ x : Fin (n+1) → I, (∏ j∈(univ : Finset (Fin (n+1))).erase s,v (x j))*c (x s)*degreeRead p p₀ x) =
      ∑ i,∑ y : Fin n → I,
        c i*(∏ j,v (y j))*entropyMass
          ((Channel.Z (oldWord p y)/Channel.Z (oldWord p₀ y))*
             edgeRatio k (u i) (q y) (p i).p (degreeOut p y)) := by
    let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => I) s
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro y _
    change
      (∏ j∈(univ : Finset (Fin (n+1))).erase s,v ((@Fin.insertNth n (fun _ => I) s i y) j))*
        c ((@Fin.insertNth n (fun _ => I) s i y) s)*
          degreeRead p p₀ (@Fin.insertNth n (fun _ => I) s i y) = _
    have hprd : (∏ j∈(univ : Finset (Fin (n+1))).erase s,v ((@Fin.insertNth n (fun _ => I) s i y) j)) =
        ∏ j,v (y j) := by
      let f (j : Fin (n+1)) := if j=s then 1 else v ((@Fin.insertNth n (fun _ => I) s i y) j)
      calc
        _ = ∏ j∈(univ : Finset (Fin (n+1))).erase s,f j := by
          apply prod_congr rfl
          intro j hj
          simp [f,(mem_erase.mp hj).1]
        _ = ∏ j,f j := prod_erase univ (by simp [f])
        _ = _ := by
          rw [Fin.prod_univ_succAbove _ s]
          simp [f,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]
    rw [hprd,Fin.insertNth_apply_same]
    unfold degreeRead
    rw [put_word p s i y,put_word p₀ s i y]
    have hh := actual_colour_likelihood (p i) (p₀ i) (fun j => p (y j)) (fun j => p₀ (y j))
      (q y) (u i) (hu i) (hq y)
    change Channel.Z (p i::oldWord p y)/Channel.Z (p₀ i::oldWord p₀ y) =
      (Channel.Z (oldWord p y)/Channel.Z (oldWord p₀ y))*
        edgeRatio k (u i) (q y) (p i).p (degreeOut p y) at hh
    rw [hh]
    ring
  let B := ∑ i,∑ y : Fin n → I,
        c i*(∏ j,v (y j))*entropyMass
          ((Channel.Z (oldWord p y)/Channel.Z (oldWord p₀ y))*
             edgeRatio k (u i) (q y) (p i).p (degreeOut p y))
  calc
    _ = ∑ _ : Fin (n+1), B := by
      apply sum_congr (by ext; simp)
      intro s _
      unfold B
      convert hm s using 1
      apply sum_congr (by ext; simp)
      intro x _
      congr 2
      all_goals apply prod_congr (by ext; simp)
      all_goals intro j _; rfl
    _ = (n+1:ℝ)*B := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rfl
    _ = _ := by
      unfold B
      rw [marked_insertion k c u (fun i => (p i).p) (fun y : Fin n → I => ∏ j,v (y j))
        q (fun y => Channel.Z (oldWord p y)/Channel.Z (oldWord p₀ y)) (degreeOut p) hb]
      rfl

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_regular_star_variation