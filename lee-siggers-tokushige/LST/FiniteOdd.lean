module

public import LST.FiniteProduct

@[expose] public section

namespace LST
open Finset
noncomputable section
variable {t i m n : ℕ} {p z v u : ℝ} {A B : Family n}

def Bound (t : ℕ) (p v : ℝ) (A B : Family n) : Prop :=
  μ p A * μ p B ≤ v ∧ (μ p A * μ p B = v → Entry t p v A B)

def oddValue (p : ℝ) (t n i : ℕ) :=
  max (H p n i * H p n (i+1)) (G p t i ^ 2)

theorem share_center (ht : 2 ≤ t) (hm : m = t+2*i) :
    share m i = eta t i / (1+eta t i) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  unfold share eta
  rw [hm];push_cast;field_simp;ring

theorem center_level (hm : m = t+2*i) (ht : 2 ≤ t) (p : ℝ) :
    level p (m+1) (i+1) (share m i) = G p t i := by
  rw [level_succ,← share_atom p (by omega : i < m),H_loss p (by omega : i ≤ m),G,← hm];ring

namespace Law
variable (h : Law t p z)
include h

theorem center_arc (hm : m = t+2*i) :
    1-arc (eta t i*eta t i) (share m i) = share m i := by
  have a := h.ep i
  have b := h.eu i
  have e := arcDen_pos (mul_pos a a) ((mul_le_of_le_one_left a.le b.le).trans b.le) (share_pos m i).le
  suffices e1 : 1-share m i = arc (eta t i*eta t i) (share m i) by linarith
  rw [arc,eq_div_iff e.ne']
  rw [share_center h.size hm]
  unfold arcDen
  field_simp;ring

theorem middle_hit (hm : m = t+2*i) (hi : eta t i ≤ z)
    {C D : Family (m+1)} (hc : Partners t C D)
    (ea : μ p C = G p t i) (eb : μ p D = G p t i) : Common t i C D := by
  have ht := h.size
  have hl := center_level hm ht p
  have hs := share_pos m i
  have he := share_lt (by omega : i < m)
  have one {A B : Family (m+1)} (hd : Partners t A B)
      (a : μ p A = G p t i) (b : μ p B = G p t i) :
      A = pad (lower A) ∧ μ p (lower A) = H p m i := by
    have e := (h.central (by omega : m = t+i+i) hi hi hd hs.le he.le (hl.trans a.symm)).2
    rw [h.center_arc hm,hl] at e
    rcases e b with ⟨e',_⟩|⟨e',_,f⟩
    · exact (e'.elim hs.ne' he.ne).elim
    exact ⟨e',f⟩
  obtain ⟨a,ma⟩ := one hc ea eb
  obtain ⟨b,mb⟩ := one hc.symm eb ea
  have h0 := (h.even hm (fun _ e => (h.em e).le.trans hi) (hc.unpad a b) ma mb).resolve_right
    (fun k => k.1.not_ge hi)
  rw [a,b];exact h0.pad_pair

theorem odd_arc (hm : m = t+2*i) (hi : eta t i ≤ z)
    {C D : Family (m+1)} (hc : Partners t C D)
    (hu : 0 ≤ u) (hu' : u < 1) (ex : level p (m+1) (i+1) u = μ p C) :
    Bound t p (oddValue p t (m+1) i) C D := by
  have ht := h.size
  obtain ⟨e,f⟩ := h.central (by omega : m = t+i+i) hi hi hc hu hu'.le ex
  have hp := measure_pos h.pos h.unit hc.an
  have b : μ p C * level p (m+1) (i+1) (1-arc (eta t i*eta t i) u) ≤ oddValue p t (m+1) i := by
    rw [← ex,oddValue,← center_level hm ht,share_center ht hm,level_succ,level_succ,level_succ,H_step]
    exact symmetric_arc (h.ep i) (h.eu i) hu hu'.le _ _
  have mb := mul_le_mul_of_nonneg_left e hp.le
  refine ⟨mb.trans b, fun eq => ?_⟩
  have ey := (mul_right_inj' hp.ne').mp (le_antisymm mb (b.trans_eq eq.symm))
  rw [← eq]
  rcases f ey with ⟨h0,ha⟩|⟨_,rfl,_⟩
  · have e0 := h0.resolve_right hu'.ne
    rw [e0,level_succ,zero_mul,add_zero] at ex
    rw [e0,arc_zero,sub_zero,level_one] at ey
    have ea := threshold_unique h.pos h.unit (by omega) ex.symm ha
    have eb := mass_injective h.pos h.unit
      (threshold_partner (by omega) (by omega : m+1 = t+i+(i+1)) hc.cross ea)
      (by rw [threshold_mass p (by omega),ey])
    exact .inr ⟨i+1,by omega,by omega,by rw [← ex,ey];rfl,.inl ⟨ea,eb⟩⟩
  · rw [h.center_arc hm,center_level hm ht] at ey
    rw [center_level hm ht] at ex
    exact .inl ⟨i,by rw [← ex,ey,sq],h.middle_hit hm hi hc ex.symm ey⟩

theorem odd_product (hn : n = t+2*i+1) (hi : eta t i ≤ z)
    (hc : Partners t A B) (ho : μ p A ≤ μ p B) :
    Bound t p (oddValue p t n i) A B := by
  have ht := h.size
  rcases lt_or_ge (μ p A) (H p n i) with e|e
  · have b := h.below_knot (by omega : n = t+i+(i+1)) (Nat.le_succ i) hi hc e
    rw [h.flat_total hi le_rfl] at b
    have l : μ p A*μ p B < oddValue p t n i := b.trans_le (le_max_left _ _)
    exact ⟨l.le,fun eq => (l.ne eq).elim⟩
  have hl : μ p A < H p n (i+1) := by
    by_contra! he
    have g := h.capped (by omega : n = t+i+i+1) hi hc zero_le_one le_rfl
      (by rw [level_one];exact he)
    simp [graph,h.flat_total hi (Nat.le_succ _)] at g
    exact (H_strict h.pos h.unit (Nat.lt_succ_self i) (by omega : i+1 ≤ n)).not_ge
      (he.trans (ho.trans g))
  subst n
  have ha := atom_pos h.pos h.unit (by omega : i+1 ≤ t+2*i+1)
  rw [H_step] at hl
  exact h.odd_arc rfl hi hc (div_nonneg (sub_nonneg.mpr e) ha.le)
    ((div_lt_one ha).mpr (by linarith)) (by rw [level_succ,div_mul_cancel₀ _ ha.ne'];ring)
end Law
end
end LST
