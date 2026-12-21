module

public import RemovalTerminalLawEarlyTrackingBFLRoleBootstrap
@[expose] public section

namespace JSP960.RemovalTerminalLaw

def bflTemplateScale (n p : ℝ) (s : LadderState) : ℝ :=
  n^(s.last-1)*p^s.edges.card

theorem bflTemplateScale_pos (n p : ℝ) (hn : 0<n) (hp : 0<p) (s : LadderState) :
    0<bflTemplateScale n p s := by unfold bflTemplateScale; positivity

@[simp] theorem bflTemplateScale_empty (n p : ℝ) :
    bflTemplateScale n p emptyLadder=1 := by simp [bflTemplateScale,emptyLadder]

theorem bflTemplateScale_step (n p : ℝ) (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c=some t) :
    bflTemplateScale n p t = (n*p^c.edgeCount)*bflTemplateScale n p s := by
  have H := ladderStep_good_count s t c hs h
  have he : t.last-1=s.last-1+1 := by have := hs.1; omega
  simp only [bflTemplateScale,he,H.2.2,pow_add,pow_one]
  ring

theorem bflTemplateScale_p_change (n p x : ℝ) (s : LadderState) :
    bflTemplateScale n (p*(1-x)) s=bflTemplateScale n p s*(1-x)^s.edges.card := by
  simp [bflTemplateScale,mul_pow,mul_assoc]

theorem bflTemplateBarrier_p_change (n p x L : ℝ) (s : LadderState)
    (hp : p≠0) (hx : x≠1) (he : 1≤s.edges.card) :
    L*bflTemplateScale n (p*(1-x)) s/(p*(1-x)) =
      (L*bflTemplateScale n p s/p)*(1-x)^(s.edges.card-1) := by
  rw [bflTemplateScale_p_change]
  have hn : 1-x≠0 := fun h => hx (by linarith)
  have H : (1-x)^s.edges.card=(1-x)^(s.edges.card-1)*(1-x) := by
    rw [←pow_succ,show s.edges.card-1+1=s.edges.card by omega]
  rw [H]
  field_simp [hp,hn]


end JSP960.RemovalTerminalLaw
