module

public import BookPrivateCavitySameMReservoirCutInversion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E V K : Type*} [DecidableEq E] [DecidableEq V] [Fintype V] [DecidableEq K]

omit [DecidableEq K] [DecidableEq E] [Fintype V] in
theorem crossing_cut_empty (L : Finset E) (u v : E→V) : crossingSet L u v ∅=∅ := by
  ext e
  simp [crossingSet]

omit [DecidableEq K] [DecidableEq E] in
theorem crossing_cut_full (L : Finset E) (u v : E→V) : crossingSet L u v Finset.univ=∅ := by
  ext e
  simp [crossingSet]

omit [DecidableEq K] [Fintype V] in
theorem cutSelector_empty_char (p : Finset V) : colorChar p (cutSelector ∅)=1 := by
  simp [colorChar,cutSelector,boolSign]

omit [DecidableEq K] in
theorem cutSelector_full_char (p : Finset V) (heven : p.card%2=0) :
    colorChar p (cutSelector Finset.univ)=1 := by
  simp [colorChar,cutSelector,boolSign,neg_one_pow_mod_two,heven]

omit [DecidableEq K] in
theorem cut_sum_decompose (f : Finset V→ℂ) (hV : 0<Fintype.card V) :
    (∑ S,f S)=f ∅+f Finset.univ+∑ S∈nontrivialCuts,f S := by
  have hne : (∅ : Finset V)≠Finset.univ := by
    intro he
    have h := congrArg Finset.card he
    simp at h
    omega
  have hem : (∅ : Finset V)∈(Finset.univ : Finset (Finset V)).erase Finset.univ :=
    Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have hT : nontrivialCuts = ((Finset.univ : Finset (Finset V)).erase Finset.univ).erase ∅ := by
    ext S
    simp [nontrivialCuts,Finset.mem_erase]
  rw [hT]
  have hs := Finset.sum_erase_add (s:=(Finset.univ : Finset (Finset V)).erase Finset.univ) (f:=f) hem
  have ht := Finset.sum_erase_add (s:=(Finset.univ : Finset (Finset V))) (f:=f)
    (Finset.mem_univ (Finset.univ : Finset V))
  rw [←ht,←hs]
  ring

theorem reservoir_parity_count_error (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (u v : E→V) (hUV : ∀ e∈L,u e≠v e) (p S₀ : Finset V) (heven : p.card%2=0)
    (hV : 0<Fintype.card V) (a B : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hF : ∀ e∈L,Compatible A C {e})
    (hMax : ∀ S,(crossingSet L u v S).card≤(crossingSet L u v S₀).card)
    (hCross : ∀ S : Finset V, B*((min S.card (Fintype.card V-S.card):ℕ):ℝ)≤
      ((crossingSet L u v S).card:ℝ))
    (t q : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q) (hζn : ‖ζ‖=1) (hql : L.card<q) (ht : t<q) :
    let b₀ : ℝ := (L\crossingSet L u v S₀).card
    ‖((Fintype.card (V→Bool):ℂ) *
       (paritySizePartition L A C t (incidenceBoundary (fun e => {u e,v e})) p (fun _ => a) : ℝ))
      -2*exactSizeSigned L A C ∅ a t‖ ≤
        ‖partition L A C (fun _ => (a:ℂ))‖ *
         (2*((1+Real.exp (-(a/8)*B))^Fintype.card V-1)+
          2*Real.exp (-(a/24)*b₀)*(1+Real.exp (-(a/24)*B))^Fintype.card V) := by
  dsimp only
  rw [exact_parity_cut_inversion L A C u v hUV p a t,cut_sum_decompose _ hV,
    crossing_cut_empty, crossing_cut_full,cutSelector_empty_char,cutSelector_full_char p heven]
  push_cast
  simp only [one_mul]
  have hcancel (x y : ℂ) : x+x+y-2*x=y := by ring
  rw [hcancel]
  let Z := partition L A C (fun _ => (a:ℂ))
  have hZ : Z≠0 := (reservoir_complex_zero_free Δ L A C (fun _ => (a:ℂ)) a ha hA
    (by linarith) (fun _ => by simp [Complex.norm_real,abs_of_nonneg ha])).1
  have hbound (S : Finset V) :
      ‖(colorChar p (cutSelector S):ℂ)*exactSizeSigned L A C (crossingSet L u v S) a t‖ ≤
      ‖Z‖*(1-a/8)^(min (crossingSet L u v S).card (L\crossingSet L u v S).card) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hsign : |colorChar p (cutSelector S)|=1 := by
      rcases colorChar_is_sign p (cutSelector S) with h|h <;> simp [h]
    rw [hsign,one_mul]
    have hh := reservoir_exactSize_signed_bound Δ L A C (crossingSet L u v S)
      (crossingSet_subset L u v S) a ha hA hsmall hF t q ζ hζ hζn hql ht
    change ‖exactSizeSigned L A C (crossingSet L u v S) a t/Z‖≤_ at hh
    rw [norm_div] at hh
    simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr hZ)).mp hh
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun S _ => hbound S)).trans ?_
  rw [←Finset.mul_sum]
  have ha' : a≤8 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  exact mul_le_mul_of_nonneg_left (reservoir_cut_entropy_bound L u v S₀ a B ha ha' hMax hCross)
    (norm_nonneg Z)

end JSP960.BookPrivateCavity.SameM.Reservoir
