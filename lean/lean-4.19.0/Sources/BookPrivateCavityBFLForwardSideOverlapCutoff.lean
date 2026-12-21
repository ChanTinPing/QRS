module

public import BookPrivateCavityBFLForwardSideOverlap
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

def ForwardSideFan.oldSlots {k : ℕ} (F : ForwardSideFan k)
    (f : ℕ→ℕ) (V : Finset ℕ) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => f (F.label i) ∈ V)

def ForwardSideFan.oldTests {k : ℕ} (F : ForwardSideFan k)
    (f : ℕ→ℕ) (E : Finset Edge) : Finset Edge :=
  F.edges.filter (fun e => canonicalEdge (f e.1) (f e.2) ∈ E)

/-- Physical intersection, not a formal guess about a priori overlaps:
if an image edge is previously tested, both of its concrete endpoints
have been exposed. In the template these endpoints are either already
pinned roots or precisely the actual old free slots. -/
theorem ForwardSideFan.oldTests_subset_exposed {k : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I)
    (f : ℕ→ℕ) (V : Finset ℕ) (E : Finset Edge)
    (hE : ∀ e∈E, e.1∈V ∧ e.2∈V) :
    F.oldTests f E ⊆ F.edges.filter (fun e =>
      e.1∈I ∪ (F.oldSlots f V).image F.label ∧
      e.2∈I ∪ (F.oldSlots f V).image F.label) := by
  intro e he
  obtain ⟨he,hOld⟩ := Finset.mem_filter.mp he
  have h := hE _ hOld
  have hEnds : f e.1∈V ∧ f e.2∈V := (edge_endpoints_mem V).mp h
  have hV (x : ℕ) (hV : x ∈ F.vertices Finset.univ) (hfx : f x ∈ V) :
      x∈I ∪ (F.oldSlots f V).image F.label := by
    rw [ForwardSideFan.vertices] at hV
    rcases Finset.mem_union.mp hV with hAnc | hFree
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hAnc
      apply Finset.mem_union_left
      rcases hAnc with rfl | rfl | rfl
      exacts [hI.1,hI.2.1,hI.2.2.1]
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hFree
      apply Finset.mem_union_right
      exact Finset.mem_image_of_mem F.label (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfx⟩)
  exact Finset.mem_filter.mpr ⟨he,hV _ (F.edge_endpoints _ he).1 hEnds.1,
    hV _ (F.edge_endpoints _ he).2 hEnds.2⟩

end JSP960.BookPrivateCavity

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem ForwardSideFan.uniform_overlap_scale_at_cutoff {k : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (A : Finset (Fin (k+1)))
    (hA : A.Nonempty)
    (J : Finset Edge) (hJ : J ⊆ F.edges.filter
      (fun e => e.1 ∈ I ∪ A.image F.label ∧ e.2 ∈ I ∪ A.image F.label))
    (M : ℕ) (hM : 3≤M) (hK : k+1=M-1)
    {N p : ℝ} (hN : 1 ≤ N) (hp : N^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1) :
    N^(k+1-A.card)*p^(F.edges.card-J.card) ≤
      (N^(k+1)*p^F.edges.card)/N^(2/(M:ℝ)) := by
  have hNp : 0 < N := by linarith
  have hpp : 0 < p := (Real.rpow_pos_of_pos hNp _).trans_le hp
  have hMp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hpPow : N^(2/(M:ℝ)) ≤ N*p^2 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hNp.le _) hp 2) hNp.le
    refine le_trans ?_ hh
    apply le_of_eq
    symm
    rw [← Real.rpow_natCast (N^_),← Real.rpow_mul hNp.le]
    calc
      _ = N^(1:ℝ)*N^((-(1/2:ℝ)+1/(M:ℝ))*((2:ℕ):ℝ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hNp]
        congr 1
        ring
  have hD : 1≤N*p^2 :=
    (Real.one_le_rpow hN (by positivity : 0≤2/(M:ℝ))).trans hpPow
  by_cases h : A ≠ Finset.univ
  · exact (F.proper_overlap_scale I hI A hA h J hJ hNp hpp hp1 hD).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNp _) hpPow)
  · have ha : A.card=k+1 := by simp [not_not.mp h]
    rw [ha,Nat.sub_self,pow_zero,one_mul]
    refine (pow_le_one₀ hpp.le hp1).trans ?_
    have hside := F.full_overlap_scale M hM hK hN hp
    have hm' : (3:ℝ) ≤ M := by exact_mod_cast hM
    have hexp : (2:ℝ)/(M:ℝ)≤7/6 := by
      apply (div_le_iff₀ hMp).mpr
      linarith
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hNp _)).mpr
    rw [one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hN hexp).trans hside

end JSP960.BookPrivateCavity

