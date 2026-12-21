module


public import BookPrivateCavitySameMStaticActualPatternL2
public import BookPrivateCavitySameMStaticPositiveHostTests
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

def boundedPositiveTerminalUpper (A : Ω→V→V→Bool) (P : Ω→ℝ) (e : ℕ) (b η : ℝ) : Prop :=
  ∀ H : Finset (V×V), H.card≤2*e →
    (∃ rank : V→ℕ,∀ edge∈H,rank edge.1<rank edge.2) →
    (∀ v,(H.filter (fun edge=>edge.2=v)).card≤2) →
    weightedTest P (fun x=>positiveHostHit (A x) H) ≤
      (1+η)*(b^H.card*(Fintype.card V:ℝ)^(-(H.card:ℝ)/2))

theorem boundedPositiveTerminalUpper_coarse (A : Ω→V→V→Bool) (P : Ω→ℝ) (e : ℕ) (b η : ℝ)
    (hb : 0≤b) (hb' : b≤1) (hη : 0≤η) (hη' : η≤1) (hV : 0<Fintype.card V)
    (hUp : boundedPositiveTerminalUpper A P e b η)
    (H : Finset (V×V)) (hH : H.card≤2*e)
    (hRank : ∃ rank : V→ℕ,∀ edge∈H,rank edge.1<rank edge.2)
    (hDeg : ∀ v,(H.filter (fun edge=>edge.2=v)).card≤2) :
    weightedTest P (fun x=>positiveHostHit (A x) H) ≤ 2*(1/Real.sqrt (Fintype.card V))^H.card := by
  have hn : 0<(Fintype.card V:ℝ) := by exact_mod_cast hV
  have hs : (Fintype.card V:ℝ)^(-(H.card:ℝ)/2)=(1/Real.sqrt (Fintype.card V))^H.card := by
    rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hn.le,←Real.rpow_natCast,←Real.rpow_mul hn.le]
    congr 1
    ring
  have h := hUp H hH hRank hDeg
  rw [hs] at h
  refine h.trans ?_
  calc
    _ ≤ (1+η)*(1*(1/Real.sqrt (Fintype.card V))^H.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb') (by positivity)) (by linarith)
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem positivePath_disjoint_upper_by_terminal_templates (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) {L : ℕ} (b η : ℝ)
    (hUp : boundedPositiveTerminalUpper A P (2*L+1) b η)
    (f g : PositivePathVertex L↪V) (hd : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
    weightedTest P (fun ω=>positivePathEmbeddingBool (A ω) L f && positivePathEmbeddingBool (A ω) L g)≤
      (1+η)*(b^(2*L+1)*(Fintype.card V:ℝ)^(-(2*L+1:ℕ)/2:ℝ))^2 := by
  classical
  let a : PositivePathVertex L := .inl false
  let E := orientedPositivePathEdges a
  let H := E.map (positiveEdgeEmbedding f) ∪ E.map (positiveEdgeEmbedding g)
  have h := positiveEmbedded_disjoint_union_card_rank f g E E hd (positivePathRank a) (positivePathRank a)
    (fun edge he=>(orientedPositivePathEdges_member a edge he).2)
    (fun edge he=>(orientedPositivePathEdges_member a edge he).2)
    (orientedPositivePathEdges_indeg a) (orientedPositivePathEdges_indeg a)
  obtain ⟨hc,hDeg,hRank⟩ := h
  have hc' : H.card=2*(2*L+1) := by rw [show H.card=E.card+E.card from hc,orientedPositivePathEdges_card]; omega
  have he (x : Ω) : (positivePathEmbeddingBool (A x) L f && positivePathEmbeddingBool (A x) L g)=
      positiveHostHit (A x) H := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,positivePath_query_iff_actual_edge_test (A x) (hSym x) f a,
      positivePath_query_iff_actual_edge_test (A x) (hSym x) g a]
    exact (positiveHostHit_union_true (A x) _ _).symm
  simp only [he]
  refine (hUp H hc'.le hRank hDeg).trans_eq ?_
  rw [hc',Nat.mul_comm 2 (2*L+1),pow_mul]
  have hh : ((Fintype.card V:ℝ)^(-(2*L+1:ℕ)/2:ℝ))^2=
      (Fintype.card V:ℝ)^(-(2*(2*L+1):ℕ)/2:ℝ) := by
    rw [←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (by positivity)]
    push_cast
    congr 1
    ring
  rw [Nat.mul_comm (2*L+1) 2,←hh]
  ring

theorem positiveChord_disjoint_upper_by_terminal_templates (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) {L : ℕ} (hL : 0<L) (b η : ℝ)
    (hUp : boundedPositiveTerminalUpper A P (2*L+3) b η)
    (f g : PositiveChordVertex L↪V) (hd : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
    weightedTest P (fun ω=>positiveChordEmbeddingBool (A ω) L f && positiveChordEmbeddingBool (A ω) L g)≤
      (1+η)*(b^(2*L+3)*(Fintype.card V:ℝ)^(-(2*L+3:ℕ)/2:ℝ))^2 := by
  classical
  let a : PositivePathVertex L := .inl false
  let a' : PositiveChordVertex L := .inl a
  let E := orientedPositiveChordEdges a'
  let H := E.map (positiveEdgeEmbedding f) ∪ E.map (positiveEdgeEmbedding g)
  have h := positiveEmbedded_disjoint_union_card_rank f g E E hd (positiveChordRank a') (positiveChordRank a')
    (fun edge he=>(orientedPositiveChordEdges_member a' edge he).2)
    (fun edge he=>(orientedPositiveChordEdges_member a' edge he).2)
    (orientedPositiveChordEdges_indeg a') (orientedPositiveChordEdges_indeg a')
  obtain ⟨hc,hDeg,hRank⟩ := h
  have hc' : H.card=2*(2*L+3) := by
    rw [show H.card=E.card+E.card from hc]
    dsimp [E]
    rw [orientedPositiveChordEdges_card hL]
    change (2*L+1+2)+(2*L+1+2)=_
    omega
  have he (x : Ω) : (positiveChordEmbeddingBool (A x) L f && positiveChordEmbeddingBool (A x) L g)=
      positiveHostHit (A x) H := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,positiveChord_query_iff_actual_edge_test (A x) (hSym x) f a,
      positiveChord_query_iff_actual_edge_test (A x) (hSym x) g a]
    exact (positiveHostHit_union_true (A x) _ _).symm
  simp only [he]
  refine (hUp H hc'.le hRank hDeg).trans_eq ?_
  rw [hc',Nat.mul_comm 2 (2*L+3),pow_mul]
  have hh : ((Fintype.card V:ℝ)^(-(2*L+3:ℕ)/2:ℝ))^2=
      (Fintype.card V:ℝ)^(-(2*(2*L+3):ℕ)/2:ℝ) := by
    rw [←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (by positivity)]
    push_cast
    congr 1
    ring
  rw [Nat.mul_comm (2*L+3) 2,←hh]
  ring

end JSP960.BookPrivateCavity.SameM

