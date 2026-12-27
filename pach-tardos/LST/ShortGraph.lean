module

public import LST.Interval

@[expose] public section

namespace LST
open Finset
variable {t i j m : ℕ} {p z u : ℝ}

namespace Law
variable (h : Law t p z)
include h

theorem contact {C : Family (m+1)} (hc : Increasing C) (hs : Shifted C)
    (hn : ∅ ∉ lower C) (hi : i < m)
    (he : Contact (share m i) (eta t i) (gamma t z j) (prevR t z i j)
      (atom p m i) (atom p m (i+1)) (H p m i) (μ p (lower C)) (μ p (upper C)) u) :
    Hit t p z m i j C u := by
  have aux (v : ℝ) (e : μ p (lower C) = level p m i v)
      (f : μ p (upper C) = level p m (i+1) v) : ∃ k, C = threshold (m+1) k := by
    obtain ⟨_,k,b,a⟩ := (jump_level h.pos h.unit hs.extends_sections hc.sections.2.1 hn hi e.le).2 f
    exact ⟨_,sections_threshold a b⟩
  rcases he with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a⟩
  · exact .inl ⟨.inl e,aux 0 (by simpa [level]) (by simpa [level_succ])⟩
  · exact .inl ⟨.inr e,aux 1 (by simpa) (by rw [level_succ,one_mul,b])⟩
  · exact .inr ⟨same_sections (mass_injective h.pos h.unit hc.sections.2.2 e),
      fun hj => a.resolve_right (h.right_lt hj).ne⟩

theorem interval (hm : m = t+i+j) (hi : eta t i ≤ z) : Interval t p z m i j := by
  have ht := h.size
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    intro C D hc u hu hu' he
    rcases (lower C).eq_empty_or_nonempty with ec|ec
    · exact h.tip hm hc hu hu' he (.inl ec)
    rcases (lower D).eq_empty_or_nonempty with ed|ed
    · exact h.tip hm hc hu hu' he (.inr ed)
    have a := hc.ai.sections
    have b := hc.bi.sections
    have c := hc.sa.sections
    have d := hc.sb.sections
    have hl : Partners t (lower C) (upper D) :=
      ⟨ec,upper_ne hc.bi hc.bn,a.1,b.2.1,c.1,d.2,hc.cross.sections.1⟩
    have hr : Partners t (upper C) (lower D) :=
      ⟨upper_ne hc.ai hc.an,ed,a.2.1,b.1,c.2,d.1,hc.cross.sections.2⟩
    have hn : ∅ ∉ lower C := by
      intro e
      have h0 := mem_threshold.mp (hl.sub e)
      simp at h0
      omega
    have im : i < m+1 := by omega
    obtain ⟨x,y,hx,hy,ho,ex,ey,hj⟩ := h.cap hc.ai hc.sa hn im he
    have em : (1-p)*x+p*y = H p (m+1) i+(u-share (m+1) i)*atom p (m+1+1) (i+1) := by
      rw [ex,level_succ,H_loss p im.le,share_atom p im];ring
    obtain ⟨bound,eq⟩ := (h.widths hm hi).join (h.response hm hi @ih hl hx)
      (h.response hm hi @ih hr hy) ho hu hu' em hj
    rw [← μ_step p D] at bound eq
    have e := h.total_loss (by omega : j ≤ m+1)
    rw [h.raised_share hm] at e
    unfold graph param
    refine ⟨by linarith only [bound,e],fun ex' ey' => ?_⟩
    have heq := eq (by linarith only [e,bound,ey'])
    rw [(ey ex').1,(ey ex').2] at heq
    exact h.contact hc.ai hc.sa hn im heq

theorem central (hm : m = t+i+j) (hi : eta t i ≤ z) (hj : eta t j ≤ z)
    {C D : Family (m+1)} (hc : Partners t C D) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : level p (m+1) (i+1) u = μ p C) :
    μ p D ≤ level p (m+1) (j+1) (1-arc (eta t i*eta t j) u) ∧
    (μ p D = level p (m+1) (j+1) (1-arc (eta t i*eta t j) u) →
      ((u = 0 ∨ u = 1) ∧ ∃ k, C = threshold (m+1) k) ∨
      (C = pad (lower C) ∧ u = share m i ∧ μ p (lower C) = H p m i)) := by
  have e := h.interval hm hi C D hc u hu hu' he.le
  have eg : graph t p z (m+1) i j u = level p (m+1) (j+1) (1-arc (eta t i*eta t j) u) := by
    rw [graph,raised,param,gamma,min_eq_right hj,h.flat_total hj (Nat.le_succ _),
      h.flat hj,one_mul,level_succ,mul_comm (atom _ _ _)]
  rw [eg] at e
  exact ⟨e.1,fun g => (e.2 he g).imp_right fun ⟨a,b⟩ => ⟨a,b hj⟩⟩
end Law
end LST
