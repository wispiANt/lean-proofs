module

public import LST.Raised
public import LST.TailApplication

@[expose] public section

namespace LST
noncomputable section
open Finset

structure Partners {n : ℕ} (t : ℕ) (A B : Family n) : Prop where
  an : A.Nonempty
  bn : B.Nonempty
  ai : Increasing A
  bi : Increasing B
  sa : Shifted A
  sb : Shifted B
  cross : Cross t A B

variable {t i j m n k : ℕ} {p z x u : ℝ} {A B : Family n}

theorem Partners.symm (h : Partners t A B) : Partners t B A :=
  ⟨h.bn,h.an,h.bi,h.ai,h.sb,h.sa,h.cross.symm⟩

theorem Partners.sub (h : Partners t A B) : A ⊆ threshold n t := by
  obtain ⟨b,hb⟩ := h.bn
  exact fun a ha => mem_threshold.mpr ((h.cross a ha b hb).trans (card_le_card inter_subset_left))

theorem Partners.size (h : Partners t A B) (hp : 0 < p) (hq : p < 1) (hn : n = t+i) :
    μ p A ≤ H p n i := by
  have e := μ_mono hp hq h.sub
  rwa [show t = n-i by omega,threshold_mass p (by omega)] at e

theorem mass_injective (hp : 0 < p) (hq : p < 1) (ha : A ⊆ B) (he : μ p A = μ p B) : A = B := by
  by_contra hn
  obtain ⟨a,hb,ha'⟩ := exists_of_ssubset (show A ⊂ B from ⟨ha,fun e => hn (Subset.antisymm ha e)⟩)
  have := sub_pos.mpr hq
  exact (show μ p A < μ p B from sum_lt_sum_of_subset ha hb ha' (by positivity)
    (by intros; positivity)).ne he

theorem threshold_unique (hp : 0 < p) (hq : p < 1) (hi : i ≤ n)
    (he : μ p A = H p n i) (ha : ∃ k, A = threshold n k) : A = threshold n (n-i) := by
  obtain ⟨k,rfl⟩ := ha
  rw [← threshold_mass p hi] at he
  rcases le_total k (n-i) with h|h
  · exact (mass_injective hp hq (fun _ ha => mem_threshold.mpr (h.trans (mem_threshold.mp ha))) he.symm).symm
  · exact mass_injective hp hq (fun _ ha => mem_threshold.mpr (h.trans (mem_threshold.mp ha))) he

theorem upper_ne {C : Family (m+1)} (hc : Increasing C) (hn : C.Nonempty) :
    (upper C).Nonempty := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨univ,mem_upper.mpr (hc _ ha _ ?_)⟩
  intro i _
  induction i using Fin.lastCases <;> simp

theorem lower_void {C : Family (m+1)} (hc : Increasing C) (hn : C.Nonempty) (hs : Shifted C)
    (he : lower C = ∅) : C = threshold (m+1) (m+1) := by
  have e := empty_extends hs.extends_sections he (upper_ne hc hn)
  apply sections_threshold
  · rw [he]
    ext a
    have : a.card ≤ m := by simpa using a.card_le_univ
    simp [this]
  · rw [e]
    ext a
    rw [mem_singleton,mem_threshold]
    exact ⟨by rintro rfl;simp,fun ha =>
      a.eq_univ_of_card (le_antisymm a.card_le_univ (by simpa))⟩

theorem same_sections {C : Family (m+1)} (he : lower C = upper C) : C = pad (lower C) := by
  ext a
  obtain ⟨a,rfl|rfl⟩ := section_cases a
  · simp
  · rw [mem_pad,proj_last,proj_incl,he,mem_upper]

def graph (t : ℕ) (p z : ℝ) (n i j : ℕ) (u : ℝ) :=
  total t p z n j + raised t p z n (j+1)*(1-arc (param t z i j) u)

def Hit (t : ℕ) (p z : ℝ) (m i j : ℕ) (A : Family (m+1)) (u : ℝ) : Prop :=
  ((u = 0 ∨ u = 1) ∧ ∃ k, A = threshold (m+1) k) ∨
    (A = pad (lower A) ∧ (eta t j ≤ z → u = share m i ∧ μ p (lower A) = H p m i))

def Interval (t : ℕ) (p z : ℝ) (m i j : ℕ) : Prop :=
  ∀ (A B : Family (m+1)), Partners t A B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    level p (m+1) (i+1) u ≤ μ p A →
    μ p B ≤ graph t p z (m+1) i j u ∧
    (level p (m+1) (i+1) u = μ p A → μ p B = graph t p z (m+1) i j u → Hit t p z m i j A u)

namespace Law
variable (h : Law t p z)
include h

theorem tip (hm : m = t+i+j) {C D : Family (m+1)} (hc : Partners t C D)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (he : level p (m+1) (i+1) u ≤ μ p C)
    (hem : lower C = ∅ ∨ lower D = ∅) :
    μ p D ≤ graph t p z (m+1) i j u ∧
    (level p (m+1) (i+1) u = μ p C → μ p D = graph t p z (m+1) i j u → Hit t p z m i j C u) := by
  have hp := h.pos
  have hq := h.unit
  have hi : i+1 ≤ m+1 := by omega
  have hj : j+1 ≤ m+1 := by omega
  have hw := atom_pos hp hq hi
  rcases hem with e|e
  · have ec := lower_void hc.ai hc.an hc.sa e
    have em : μ p C = H p (m+1) 0 := by rw [ec]; exact threshold_mass p (Nat.zero_le _)
    rw [em,level_succ] at he
    have hh := H_mono hp hq (Nat.zero_le i) (by omega : i ≤ m+1)
    have eu : u = 0 := by
      by_contra hn
      linarith only [hh,he,mul_pos (lt_of_le_of_ne hu (Ne.symm hn)) hw]
    have ei : i = 0 := by
      by_contra hn
      linarith only [he,mul_nonneg hu hw.le,H_strict hp hq (by omega : 0 < i) (by omega : i ≤ m+1)]
    refine ⟨?_,fun _ _ => .inl ⟨.inl eu,_,ec⟩⟩
    rw [graph,eu,arc_zero,sub_zero,mul_one,← total_step]
    exact (hc.symm.size hp hq (by omega : m+1 = t+(j+1))).trans (h.dominates hj)
  · have ed := lower_void hc.bi hc.bn hc.sb e
    have em : μ p D = H p (m+1) 0 := by rw [ed]; exact threshold_mass p (Nat.zero_le _)
    have hh := H_mono hp hq (Nat.zero_le j) (by omega : j ≤ m+1)
    have hy := h.dominates (by omega : j ≤ m+1)
    have hr := h.rp hj
    have g := arc_unit (h.cp i j) (h.cu i j).le hu hu'
    unfold graph
    refine ⟨by linarith only [em,hh,hy,mul_nonneg hr.le (sub_nonneg.mpr g.2)],fun ex ey => ?_⟩
    have ej : j = 0 := by
      by_contra hn
      linarith only [ey,em,hy,mul_nonneg hr.le (sub_nonneg.mpr g.2),
        H_strict hp hq (by omega : 0 < j) (by omega : j ≤ m+1)]
    have eu : u = 1 := by
      by_contra hn
      have lt : arc (param t z i j) u < 1 := by
        rw [arc,div_lt_one (arcDen_pos (h.cp i j) (h.cu i j).le hu)]
        unfold arcDen
        linarith only [mul_pos (h.cp i j) (sub_pos.mpr (lt_of_le_of_ne hu' hn))]
      linarith only [ey,em,hh,hy,mul_pos hr (sub_pos.mpr lt)]
    rw [eu,level_one] at ex
    refine .inl ⟨.inr eu,t,mass_injective hp hq hc.sub ?_⟩
    rw [← ex,show t = m+1-(i+1) by omega,threshold_mass p hi]


theorem response (hm : m+1 = t+i+j) (hi : eta t i ≤ z)
    (ih : ∀ a b, m = t+a+b → eta t a ≤ z → Interval t p z m a b)
    {C D : Family (m+1)} (hc : Partners t C D) (hx : x ≤ μ p C) :
    Response (prevL t z i j) (prevR t z i j) (atom p (m+1) i) (atom p (m+1) (i+1))
      (raised t p z (m+1) j) (raised t p z (m+1) (j+1)) (H p (m+1) i)
      (total t p z (m+1) j) x (μ p D) := by
  have ht := h.size
  constructor
  · intro v hv hv' ev
    cases i with
    | zero =>
      have h1 := hc.symm.size h.pos h.unit (by omega : m+1 = t+j)
      have h2 := h.dominates (by omega : j ≤ m+1)
      have hl : 0 < prevL t z 0 j := half_pos (h.cp 0 j)
      have hl' : prevL t z 0 j ≤ 1 := by simp [prevL]; linarith [h.cu 0 j]
      exact (h1.trans h2).trans (le_add_of_nonneg_right
        (mul_nonneg (h.rp (by omega : j+1 ≤ m+1)).le (sub_nonneg.mpr
          (arc_unit hl hl' (sub_nonneg.mpr hv') (sub_le_self 1 hv)).2)))
    | succ i =>
      have el : level p (m+1) (i+1) (1-v) ≤ μ p C := by
        rw [level,sub_sub_cancel,ev]; exact hx
      have e := (ih i j (by omega) ((h.em (by omega : i < i+1)).le.trans hi) C D hc _
        (sub_nonneg.mpr hv') (sub_le_self 1 hv) el).1
      simpa [prevL,graph,backArc] using e
  · intro v hv hv' ev
    cases j with
    | zero =>
      have h1 := hc.size h.pos h.unit (by omega : m+1 = t+i)
      have h2 := atom_pos h.pos h.unit (by omega : i+1 ≤ m+1)
      have e0 : v = 0 := by
        by_contra hn
        linarith only [ev,hx,h1,mul_pos (lt_of_le_of_ne hv (Ne.symm hn)) h2]
      rw [e0,arc_zero,mul_zero,sub_zero]
      cases i with
      | zero =>
        exact (hc.symm.size h.pos h.unit (by omega : m+1 = t+0)).trans (h.dominates (Nat.zero_le _))
      | succ i =>
        have el : level p (m+1) (i+1) 1 ≤ μ p C := by rw [e0,zero_mul,add_zero] at ev;rw [level_one,ev];exact hx
        simpa [graph] using (ih i 0 (by omega) ((h.em (by omega : i < i+1)).le.trans hi)
          C D hc 1 zero_le_one le_rfl el).1
    | succ j =>
      have el : level p (m+1) (i+1) v ≤ μ p C := by rw [level_succ,ev];exact hx
      have e := (ih i j (by omega) hi C D hc v hv hv' el).1
      simp only [prevR,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,total_step]
      unfold graph at e
      linarith only [e]

theorem cap {C : Family (m+1)} (hc : Increasing C) (hs : Shifted C) (hn : ∅ ∉ lower C)
    (hi : i < m) (hx : x ≤ μ p C) :
    ∃ a b : ℝ, a ≤ μ p (lower C) ∧ b ≤ μ p (upper C) ∧ a ≤ b ∧ (1-p)*a+p*b = x ∧
    (x = μ p C → a = μ p (lower C) ∧ b = μ p (upper C)) ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → a ≤ H p m i-v*atom p m i → b ≤ H p m i+(1-v)*atom p m (i+1) := by
  have hp := h.pos
  have hq := h.unit
  have e := μ_mono hp hq hc.sections.2.2
  rw [μ_step] at hx
  rcases lt_or_ge x (μ p (lower C)) with ex|ex
  · refine ⟨x,x,ex.le,ex.le.trans e,le_rfl,by ring,?_,?_⟩
    · intro eq;rw [μ_step] at eq; linarith only [eq,ex,mul_le_mul_of_nonneg_left e hp.le]
    · intro v hv hv' he
      linarith only [he,mul_nonneg hv (atom_pos hp hq hi.le).le,
        mul_nonneg (sub_nonneg.mpr hv') (atom_pos hp hq hi).le]
  · let b := (x-(1-p)*μ p (lower C))/p
    have eb : (1-p)*μ p (lower C)+p*b = x := by unfold b;field_simp;ring
    have bb : b ≤ μ p (upper C) := (mul_le_mul_iff_right₀ hp).mp (by linarith)
    refine ⟨_,b,le_rfl,bb,(mul_le_mul_iff_right₀ hp).mp (by linarith),eb,?_,?_⟩
    · intro eq
      rw [μ_step] at eq
      exact ⟨rfl,mul_left_cancel₀ hp.ne' (by linarith)⟩
    · intro v _ _ he
      have hl : μ p (lower C) ≤ level p m i (1-v) := by rw [level,sub_sub_cancel]; exact he
      rw [← level_succ]
      exact bb.trans (jump_level hp hq hs.extends_sections hc.sections.2.1 hn hi hl).1
end Law
end
end LST
