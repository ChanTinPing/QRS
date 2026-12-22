module

public import TrueFourCycleBirthColour
@[expose] public section

/-! An ordinary fixed-initial-anchor link is an oriented parent forest.
Along a simple link path starting at rank zero each step is necessarily
forward in the vertex-birth order. This extracts the unique ordinary
arm of a marked actual core without assuming a link tree externally. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

/-- One ordinary triangle in the link of an initial anchor.
The removed (all-initial) seed face does not furnish a link edge. -/
def ordinaryAnchorLink (E : Enrollment) (v x y : ℕ) : Prop :=
  x ≠ v ∧ y ≠ v ∧ x ≠ y ∧
  edge v x ∈ E.ordinary ∧ edge v y ∈ E.ordinary ∧
  edge x y ∈ E.ordinary ∧ edge x y ∉ E.seed

theorem ordinaryAnchorLink_symm (E : Enrollment) (v : ℕ) :
    ∀ ⦃x y⦄, ordinaryAnchorLink E v x y → ordinaryAnchorLink E v y x := by
  rintro x y ⟨hx,hy,hxy,ha,hb,hc,hd⟩
  exact ⟨hy,hx,hxy.symm,hb,ha,by rw [edge_comm]; exact hc,by rw [edge_comm]; exact hd⟩

theorem ordinaryAnchorLink_strict {E : Enrollment} {v x y : ℕ}
    (h : ordinaryAnchorLink E v x y) : E.rank x < E.rank y ∨ E.rank y < E.rank x := by
  rcases E.ordinaryShape x y h.2.2.2.2.2.1 with he | hL | hR
  · exact False.elim (h.2.2.2.2.2.2 he)
  · exact Or.inl hL.1
  · exact Or.inr hR.1

private theorem earlier_ordinary_is_parent {E : Enrollment} {x y : ℕ}
    (h : edge x y ∈ E.ordinary) (hxy : E.rank x < E.rank y) : x ∈ E.parents y := by
  rcases E.ordinaryShape x y h with h' | h' | h'
  · exfalso
    have hr := E.seedInitial _ h'
    rcases le_total x y with hx | hy
    · rw [edge_of_le hx] at hr
      change E.rank x = 0 ∧ E.rank y = 0 at hr
      omega
    · rw [edge_comm x y,edge_of_le hy] at hr
      change E.rank y = 0 ∧ E.rank x = 0 at hr
      omega
  · exact h'.2
  · omega

/-- Once the initial anchor is one parent of a born label, that label
has room for just one other earlier link-neighbor. -/
theorem ordinaryAnchorLink_earlier_unique {E : Enrollment} {v x y z : ℕ}
    (hv : E.rank v = 0)
    (hxy : ordinaryAnchorLink E v x y) (hzy : ordinaryAnchorLink E v z y)
    (hRx : E.rank x < E.rank y) (hRz : E.rank z < E.rank y) : x = z := by
  classical
  have hV := earlier_ordinary_is_parent hxy.2.2.2.2.1 (show E.rank v < E.rank y by omega)
  have hX := earlier_ordinary_is_parent hxy.2.2.2.2.2.1 hRx
  have hZ := earlier_ordinary_is_parent hzy.2.2.2.2.2.1 hRz
  by_contra hNe
  have hSub : ({v,x,z} : Finset ℕ) ⊆ E.parents y := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hV
    · exact hX
    · exact hZ
  have hC := (Finset.card_le_card hSub).trans (E.parentBound y)
  have hBad : ({v,x,z} : Finset ℕ).card = 3 := by
    simp [hNe,hxy.1.symm,hzy.1.symm]
  omega

def ascendingAnchorLink (E : Enrollment) (v x y : ℕ) : Prop :=
  ordinaryAnchorLink E v x y ∧ E.rank x < E.rank y

theorem ordinaryAnchorLink_simple_from_forward {E : Enrollment} {v : ℕ}
    (hv : E.rank v = 0) {x y : ℕ} {zs : List ℕ}
    (hR : E.rank x < E.rank y)
    (hP : (x::y::zs).IsChain (ordinaryAnchorLink E v))
    (hN : (x::y::zs).Nodup) :
    (x::y::zs).IsChain (ascendingAnchorLink E v) := by
  induction zs generalizing x y with
  | nil =>
    obtain ⟨hxy,_⟩ := List.isChain_cons_cons.mp hP
    exact List.isChain_cons_cons.mpr ⟨⟨hxy,hR⟩,by simp⟩
  | cons z zs ih =>
    obtain ⟨hxy,hy⟩ := List.isChain_cons_cons.mp hP
    have hyz := (List.isChain_cons_cons.mp hy).1
    have hzR : E.rank y < E.rank z := by
      rcases ordinaryAnchorLink_strict hyz with h | h
      · exact h
      · have hS := ordinaryAnchorLink_symm E v hyz
        have he := ordinaryAnchorLink_earlier_unique hv hxy hS hR h
        have hm : x ∈ y::z::zs := by simp [he]
        exact False.elim ((List.nodup_cons.mp hN).1 hm)
    exact List.isChain_cons_cons.mpr
      ⟨⟨hxy,hR⟩,ih hzR hy (List.nodup_cons.mp hN).2⟩

theorem ordinaryAnchorLink_simple_from_rank_zero {E : Enrollment} {v root : ℕ}
    (hv : E.rank v = 0) (h0 : E.rank root = 0) (zs : List ℕ)
    (hP : (root::zs).IsChain (ordinaryAnchorLink E v))
    (hN : (root::zs).Nodup) :
    (root::zs).IsChain (ascendingAnchorLink E v) := by
  cases zs with
  | nil => simp
  | cons y zs =>
    apply ordinaryAnchorLink_simple_from_forward hv _ hP hN
    rcases ordinaryAnchorLink_strict (List.isChain_cons_cons.mp hP).1 with hr | hr
    · exact hr
    · omega


/-- Downward simple arms to rank zero are unique even if the
candidate rank-zero endpoint was not named in advance. -/
theorem descendingAnchorArms_unique {E : Enrollment} {v x u w : ℕ}
    (hv : E.rank v = 0) (hu : E.rank u = 0) (hw : E.rank w = 0)
    (P Q : List ℕ)
    (hP : (x::P).IsChain (flip (ascendingAnchorLink E v)))
    (hQ : (x::Q).IsChain (flip (ascendingAnchorLink E v)))
    (hPu : (x::P).getLast? = some u) (hQw : (x::Q).getLast? = some w) : P = Q := by
  induction P generalizing x Q with
  | nil =>
    have hx : x = u := by simpa using hPu
    cases Q with
    | nil => rfl
    | cons q Q =>
      have hlt : E.rank q < E.rank x := (List.isChain_cons_cons.mp hQ).1.2
      rw [hx,hu] at hlt
      omega
  | cons p P ih =>
    cases Q with
    | nil =>
      have hx : x = w := by simpa using hQw
      have hlt : E.rank p < E.rank x := (List.isChain_cons_cons.mp hP).1.2
      rw [hx,hw] at hlt
      omega
    | cons q Q =>
      obtain ⟨hp,hTailP⟩ := List.isChain_cons_cons.mp hP
      obtain ⟨hq,hTailQ⟩ := List.isChain_cons_cons.mp hQ
      have heq : p = q := ordinaryAnchorLink_earlier_unique hv hp.1 hq.1 hp.2 hq.2
      subst q
      have hLastP : (p::P).getLast? = some u := by simpa using hPu
      have hLastQ : (p::Q).getLast? = some w := by simpa using hQw
      have hE := ih Q hTailP hTailQ hLastP hLastQ
      rw [hE]

/-- Recover the unique two-colour ordinary arm from any observed
simple physical link route starting at its seed endpoint. -/
theorem ordinaryAnchorLink_simple_path_unique {E : Enrollment} {v root root' x : ℕ}
    (hv : E.rank v = 0) (h0 : E.rank root = 0) (h0' : E.rank root' = 0)
    {P Q : List ℕ} (hP : (root::P).IsChain (ordinaryAnchorLink E v))
    (hQ : (root'::Q).IsChain (ordinaryAnchorLink E v))
    (hNP : (root::P).Nodup) (hNQ : (root'::Q).Nodup)
    (hPe : (root::P).getLast? = some x) (hQe : (root'::Q).getLast? = some x) :
    root::P = root'::Q := by
  have hPA := ordinaryAnchorLink_simple_from_rank_zero hv h0 P hP hNP
  have hQA := ordinaryAnchorLink_simple_from_rank_zero hv h0' Q hQ hNQ
  let P' := (root::P).reverse
  let Q' := (root'::Q).reverse
  have hPh : P'.head? = some x := by dsimp only [P']; rwa [List.head?_reverse]
  have hQh : Q'.head? = some x := by dsimp only [Q']; rwa [List.head?_reverse]
  obtain ⟨PP,hPP⟩ : ∃ PP, P' = x::PP := by
    cases h : P' with
    | nil => simp [h] at hPh
    | cons y ys =>
      have he : y = x := by simpa [h] using hPh
      subst y
      exact ⟨ys,rfl⟩
  obtain ⟨QQ,hQQ⟩ : ∃ QQ, Q' = x::QQ := by
    cases h : Q' with
    | nil => simp [h] at hQh
    | cons y ys =>
      have he : y = x := by simpa [h] using hQh
      subst y
      exact ⟨ys,rfl⟩
  have hPR : P'.IsChain (flip (ascendingAnchorLink E v)) := List.isChain_reverse.mp (by
    simpa [P'] using hPA : P'.reverse.IsChain (ascendingAnchorLink E v))
  have hQR : Q'.IsChain (flip (ascendingAnchorLink E v)) := List.isChain_reverse.mp (by
    simpa [Q'] using hQA : Q'.reverse.IsChain (ascendingAnchorLink E v))
  rw [hPP] at hPR
  rw [hQQ] at hQR
  have hPL : (x::PP).getLast? = some root := by rw [← hPP]; simp [P']
  have hQL : (x::QQ).getLast? = some root' := by rw [← hQQ]; simp [Q']
  have hEq := descendingAnchorArms_unique hv h0 h0' PP QQ hPR hQR hPL hQL
  have hE' : P' = Q' := by rw [hPP,hQQ,hEq]
  have hRev := congrArg List.reverse hE'
  simpa [P',Q'] using hRev

end
end JSP960.TrueFourCycle

