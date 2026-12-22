module

public import BookPrivateCavitySameMC4EdgeCounts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cycleFold (f : V→V→V→V→ℝ) : ℝ :=
  ∑ a,∑ b,∑ c,∑ d,if distinctCycle a b c d then f a b c d else 0

theorem cycleFold_add (f g : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f a b c d+g a b c d)=cycleFold f+cycleFold g := by
  unfold cycleFold
  simp_rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split <;> simp_all

theorem cycleFold_sub (f g : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f a b c d-g a b c d)=cycleFold f-cycleFold g := by
  unfold cycleFold
  simp_rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split <;> simp_all

theorem cycleFold_mul (f : V→V→V→V→ℝ) (q : ℝ) :
    cycleFold (fun a b c d => q*f a b c d)=q*cycleFold f := by
  unfold cycleFold
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_rotate (a b c d : V) :
    distinctCycle a b c d ↔ distinctCycle b c d a := by
  unfold distinctCycle
  have hab : a≠b ↔ b≠a := ⟨Ne.symm,Ne.symm⟩
  have hac : a≠c ↔ c≠a := ⟨Ne.symm,Ne.symm⟩
  have had : a≠d ↔ d≠a := ⟨Ne.symm,Ne.symm⟩
  rw [hab,hac,had]
  tauto

theorem cycleFold_rotate (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f b c d a)=cycleFold f := by
  unfold cycleFold
  let g (a b c d : V) := if distinctCycle a b c d then f b c d a else 0
  change (∑ a,∑ b,∑ c,∑ d,g a b c d)=_
  calc
    _ = ∑ b,∑ a,∑ c,∑ d,g a b c d := Finset.sum_comm
    _ = ∑ b,∑ c,∑ a,∑ d,g a b c d :=
      Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b,∑ c,∑ d,∑ a,g a b c d :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
      unfold g
      by_cases h : distinctCycle a b c d
      · rw [ite_eq_left h, ite_eq_left ((distinctCycle_rotate a b c d).mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hn => h ((distinctCycle_rotate a b c d).mpr hn))]

def rotateF (f : V→V→V→V→ℝ) : V→V→V→V→ℝ := fun a b c d => f b c d a

omit [Fintype V] [DecidableEq V] in
theorem cycleFold_rot4 (f : V→V→V→V→ℝ) : rotateF (rotateF (rotateF (rotateF f)))=f := rfl

theorem cycleFold_rotateF (f : V→V→V→V→ℝ) :
    cycleFold (rotateF f)=cycleFold f := cycleFold_rotate f

theorem cycleFold_rots4 (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f a b c d+rotateF f a b c d+
        rotateF (rotateF f) a b c d+rotateF (rotateF (rotateF f)) a b c d)=4*cycleFold f := by
  simp_rw [cycleFold_add,cycleFold_rotateF]
  ring

noncomputable def markFull (W : V→V→ℝ) (a b c d : V) := W a b*W b c*W c d*W d a
noncomputable def markPath (W : V→V→ℝ) (a b c d : V) := W a b*W b c*W c d
noncomputable def markWedge (W : V→V→ℝ) (a b c _ : V) := W a b*W b c
noncomputable def markOpp (W : V→V→ℝ) (a b c d : V) := W a b*W c d
noncomputable def markEdge (W : V→V→ℝ) (a b _ _ : V) := W a b
noncomputable def rots4 (f : V→V→V→V→ℝ) (a b c d : V) :=
  f a b c d+rotateF f a b c d+rotateF (rotateF f) a b c d+rotateF (rotateF (rotateF f)) a b c d

theorem cycleFold_rots4_def (f : V→V→V→V→ℝ) : cycleFold (rots4 f)=4*cycleFold f :=
  cycleFold_rots4 f

theorem centeredC4_mark_expansion (A : V→V→Bool) (p : ℝ) :
    signedC4 (centeredAdjacency A p)=
      (cycleFold (markFull (edgeWeight A))-4*p*cycleFold (markPath (edgeWeight A))
       +p^2*(4*cycleFold (markWedge (edgeWeight A))+2*cycleFold (markOpp (edgeWeight A)))
       -4*p^3*cycleFold (markEdge (edgeWeight A))+p^4*cycleFold (fun _ _ _ _ : V => 1))/8 := by
  let W := edgeWeight A
  let f (a b c d : V) := markFull W a b c d-p*rots4 (markPath W) a b c d+
      p^2*(rots4 (markWedge W) a b c d+(markOpp W a b c d+rotateF (markOpp W) a b c d))
      -p^3*rots4 (markEdge W) a b c d+p^4*1
  have hs : signedC4 (centeredAdjacency A p)=cycleFold f/8 := by
    unfold signedC4 cycleFold
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h : distinctCycle a b c d
    · rw [ite_eq_left h,ite_eq_left h]
      obtain ⟨hab,_,had,hbc,_,hcd⟩ := h
      unfold f cycleWeight W markFull markPath markWedge markOpp markEdge rots4 rotateF
      simp only [centeredAdjacency,hab,hbc,hcd,Ne.symm had,ite_false,edgeWeight]
      ring
    · rw [ite_eq_right h,ite_eq_right h]
  rw [hs]
  unfold f
  simp only [cycleFold_add,cycleFold_sub,cycleFold_mul,cycleFold_rots4_def,cycleFold_rotateF]
  change (_/8)=_
  ring

end JSP960.BookPrivateCavity.SameM
