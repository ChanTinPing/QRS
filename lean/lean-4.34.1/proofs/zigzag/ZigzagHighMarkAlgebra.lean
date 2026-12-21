module

public import ZigzagHighMarkMass
@[expose] public section

/-! Deterministic simplification of the high-side pair mark exponent. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x k b : ℕ}

def highMarkLeading (P Q : Finset (Finset (Fin x))) (k b : ℕ) : ℝ :=
  let S := topPoissonMean x k b
  let β := topTilt x k b
  let j := (P ∩ Q).card
  let d := (topVertices P ∩ topVertices Q).card
  (-S)+2*β*j-β*S+2*β^2*d-(5/2:ℝ)*((b:ℝ)^2*S^2/x)

theorem highMark_partition_size {P : Finset (Finset (Fin x))} {b k : ℕ}
    (pdis : (P : Set (Finset (Fin x))).PairwiseDisjoint id)
    (ps : P.card = k) (size : ∀ U ∈ P, U.card = b) : b*k ≤ x := by
  have h := card_le_univ (topVertices P)
  rwa [topVertices_card_of_disjoint pdis size,ps,Fintype.card_fin] at h

theorem highMark_common_covered (P Q : Finset (Finset (Fin x)))
    (pdis : (P : Set (Finset (Fin x))).PairwiseDisjoint id) (size : ∀ U ∈ P ∪ Q, U.card = b) :
    b*(P ∩ Q).card ≤ (topVertices P ∩ topVertices Q).card := by
  have sub : topVertices (P ∩ Q) ⊆ topVertices P ∩ topVertices Q := by
    intro v hv
    obtain ⟨U,hU,vu⟩ := mem_biUnion.mp hv
    obtain ⟨hp,hq⟩ := mem_inter.mp hU
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨U,hp,vu⟩,mem_biUnion.mpr ⟨U,hq,vu⟩⟩
  have h := card_le_card sub
  have d : (↑(P ∩ Q) : Set (Finset (Fin x))).PairwiseDisjoint id :=
    fun U hU V hV neq => pdis (mem_inter.mp hU).1 (mem_inter.mp hV).1 neq
  rwa [topVertices_card_of_disjoint d (fun U hU => size U (mem_union_left _ (mem_inter.mp hU).1))] at h

theorem highMark_local_algebra (P Q : Finset (Finset (Fin x))) (hx : 0 < x) (hk : 0 < k)
    (pdis : (P : Set (Finset (Fin x))).PairwiseDisjoint id) (ps : P.card = k) (qs : Q.card = k)
    (size : ∀ U ∈ P ∪ Q, U.card = b) :
    let S := topPoissonMean x k b
    let β := topTilt x k b
    let s := actualMarkMean x k b
    let j := (P ∩ Q).card
    let N := (2*k-j:ℕ)
    let D := ((topVertices P ∩ topVertices Q).card-b*j:ℕ)
    S-2*β*N + ((3/2:ℝ)*x*s^2-2*s*β*(b*N)+β^2*((b*N:ℝ)+2*D))-
      β^2*((P ∪ Q).card:ℝ)*((b:ℝ)+1)+(2*S+β*S) =
      highMarkLeading P Q k b + (β^2+2*s*β*b-2*β^2*b)*j := by
  intro S β s j N D
  have hN : (P ∪ Q).card = N := by
    have h := card_union_add_card_inter P Q
    rw [ps,qs] at h
    unfold N
    change (P ∪ Q).card = 2*k-(P ∩ Q).card
    omega
  have hc : j ≤ k := by rw [← ps]; exact card_le_card inter_subset_left
  have hN' : (N:ℝ) = 2*k-j := by unfold N; push_cast [Nat.cast_sub (show j ≤ 2*k by omega)]; rfl
  have hD : (D:ℝ) = ((topVertices P ∩ topVertices Q).card:ℝ)-(b:ℝ)*j := by
    unfold D
    rw [Nat.cast_sub (highMark_common_covered P Q pdis size),Nat.cast_mul]
  have sdef : s = (b:ℝ)*S/x := rfl
  have bk : β*(k:ℝ) = S := by
    unfold β topTilt S
    rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  have eq : (x:ℝ)*s^2 = (b:ℝ)^2*S^2/x := by
    rw [sdef]
    field_simp
  have hm : s*β*b*k = (b:ℝ)^2*S^2/x := by
    calc
      _ = s*b*(β*k) := by ring
      _ = _ := by rw [bk,sdef]; ring
  unfold highMarkLeading
  change S-2*β*N+((3/2:ℝ)*x*s^2-2*s*β*(b*N)+β^2*((b*N:ℝ)+2*D))-
    β^2*((P ∪ Q).card:ℝ)*((b:ℝ)+1)+(2*S+β*S) =
    -S+2*β*j-β*S+2*β^2*((topVertices P ∩ topVertices Q).card:ℝ)-
      (5/2:ℝ)*((b:ℝ)^2*S^2/x)+(β^2+2*s*β*b-2*β^2*b)*j
  rw [hN,hN',hD]
  nlinarith only [eq,hm,bk,congrArg (β*·) bk]

theorem highMark_local_algebra_error (P Q : Finset (Finset (Fin x))) (hb : 0 < b) (hx : 0 < x) (hk : 0 < k)
    (pdis : (P : Set (Finset (Fin x))).PairwiseDisjoint id) (ps : P.card = k)
    (size : ∀ U ∈ P ∪ Q, U.card = b) (small : ((P ∩ Q).card:ℝ) ≤ 10*topPoissonMean x k b) :
    let β := topTilt x k b
    let s := actualMarkMean x k b
    |(β^2+2*s*β*b-2*β^2*b)*((P ∩ Q).card:ℝ)| ≤ 50*(x:ℝ)*β^3 := by
  intro β s
  have hh := highMark_partition_size pdis ps (fun U hu => size U (mem_union_left _ hu))
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have bk : (b:ℝ)*k ≤ x := by exact_mod_cast hh
  have βn : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
  have sn : 0 ≤ s := actualMarkMean_nn _ _ _
  have sb : s ≤ β := actualMarkMean_le pdis ps (fun U hu => size U (mem_union_left _ hu)) hx hk
  have h : |β^2+2*s*β*b-2*β^2*b| ≤ 5*β^2*b := by
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_neg _).le) |>.trans ?_
    rw [abs_of_nonneg (sq_nonneg β),abs_of_nonneg (show 0 ≤ 2*s*β*b by positivity),
      abs_of_nonneg (show 0 ≤ 2*β^2*b by positivity)]
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sb
      (show (0:ℝ) ≤ 2 by norm_num)) βn) (Nat.cast_nonneg (α:=ℝ) b)
    nlinarith only [e,mul_nonneg (sq_nonneg β) (sub_nonneg.mpr b1)]
  have sc : topPoissonMean x k b = β*k := by unfold β topTilt; rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) ((P ∩ Q).card))]
  rw [sc] at small
  refine (mul_le_mul h small (by positivity) (by positivity)).trans ?_
  calc
    _ = 50*β^3*((b:ℝ)*k) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bk (by positivity)).trans_eq (by ring)

end Response.Zigzag.Replica.FibreRepair
