module

public import LST.Boundary
public import LST.Endpoint
public import LST.Star

@[expose] public section

namespace LST
open Finset
variable {n t r : ℕ} {A B : Family n} {p : ℝ}

def up (A : Family n) : Family n := univ.filter fun b => ∃ a ∈ A, a ⊆ b

@[simp] theorem mem_up {b : Point n} : b ∈ up A ↔ ∃ a ∈ A, a ⊆ b := by
  simp [up]

theorem sub_up (A : Family n) : A ⊆ up A :=
  fun a ha => mem_up.mpr ⟨a, ha, Subset.refl _⟩

theorem up_inc (A : Family n) : Increasing (up A) := by
  intro a ha b hab
  obtain ⟨c,hc,hca⟩ := mem_up.mp ha
  exact mem_up.mpr ⟨c,hc,hca.trans hab⟩

theorem Cross.upward (h : Cross t A B) : Cross t (up A) (up B) := by
  intro a ha b hb
  obtain ⟨x,hx,hxa⟩ := mem_up.mp ha
  obtain ⟨y,hy,hyb⟩ := mem_up.mp hb
  exact (h x hx y hy).trans (card_le_card (inter_subset_inter hxa hyb))

theorem measure_pos (hp : 0 < p) (hq : p < 1) (ha : A.Nonempty) : 0 < μ p A := by
  have : 0 < 1-p := by linarith
  exact sum_pos (fun a _ => by positivity) ha

theorem measure_up (hp : 0 < p) (hq : p < 1) (A : Family n) :
    μ p A ≤ μ p (up A) ∧ (μ p A = μ p (up A) → A = up A) := by
  have : 0 < 1-p := by linarith
  by_cases h : A = up A
  · exact ⟨le_of_eq (congrArg (μ p) h), fun _ => h⟩
  have lt : μ p A < μ p (up A) := by
    obtain ⟨a,ha,hn⟩ := exists_of_ssubset (show A ⊂ up A from
      ⟨sub_up A, fun hs => h (Subset.antisymm (sub_up A) hs)⟩)
    exact sum_lt_sum_of_subset (sub_up A) ha hn (by positivity) (by intros; positivity)
  exact ⟨lt.le, fun e => (lt.ne e).elim⟩

theorem full_only (ht : t = n) (h : Cross t A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    Common t 0 A B := by
  subst t
  have only (a : Point n) (h : n ≤ a.card) : a = univ :=
    a.eq_univ_of_card (le_antisymm a.card_le_univ (by simpa))
  have left (C D : Family n) (hc : C.Nonempty) (hd : D.Nonempty)
      (he : Cross n C D) : C = block n 0 univ := by
    obtain ⟨d,hd⟩ := hd
    have all : ∀ c ∈ C, c = univ := fun c h =>
      only c ((he c h d hd).trans (card_le_card inter_subset_left))
    obtain ⟨c,hc⟩ := hc
    ext a
    simp only [mem_block, inter_univ, Nat.add_zero]
    constructor
    · intro h
      rw [all a h]
      simp
    · intro h
      rw [only a h, ← all c hc]
      exact hc
  refine ⟨univ, by simp, left A B ha hb h, left B A hb ha ?_⟩
  intro b hb a ha
  rw [inter_comm]
  exact h a ha b hb

/-- The remaining upper bound and necessity direction. -/
def Interior : Prop :=
  ∀ (n t r : ℕ) (p : ℝ), 2 ≤ t → t < n → 0 < p → p < 1/2 → Wins p t r →
  ∀ A B : Family n, A.Nonempty → B.Nonempty → Increasing A → Increasing B → Cross t A B →
    μ p A * μ p B ≤ G p t r ^ 2 ∧
    (μ p A * μ p B = G p t r ^ 2 → ∃ j, Wins p t j ∧ Common t j A B)

theorem reduce_main (core : Interior) : MainStatement := by
  refine ⟨?_, endpoint, odd_half, fun _ _ _ _ ht h =>
    ⟨zero_product ht h, small_product h⟩⟩
  intro n t r p ht hp hq hr A B h
  have hp' : p < 1 := by linarith
  have pos := pow_pos (G_pos hp hp' t r) 2
  suffices upper : μ p A * μ p B ≤ G p t r ^ 2 ∧
      (μ p A * μ p B = G p t r ^ 2 → ∃ j, Wins p t j ∧ Common t j A B) from
    ⟨upper.1, upper.2, fun hw => (winners_attain hp hq ht hr hw).2⟩
  rcases A.eq_empty_or_nonempty with e | ha
  · simp [e, μ, pos.le, pos.ne]
  rcases B.eq_empty_or_nonempty with e | hb
  · simp [e, μ, pos.le, pos.ne]
  rcases eq_or_lt_of_le ht with e | ht'
  · subst t
    have hh := below_one r hp hq hr h
    exact ⟨hh.1, hh.2.mp⟩
  rcases lt_trichotomy n t with e | e | e
  · have lt := small_strict (r := r) hp hq h e
    exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  · have hc := full_only e.symm h ha hb
    obtain ⟨I,hI,eA,eB⟩ := hc
    rw [eA, eB, block_measure p hI, ← sq]
    have hm := (wins_max hp hq ht).mp hr 0
    have hg := G_pos hp hp' t 0
    refine ⟨by nlinarith, fun eq => ?_⟩
    exact ⟨0, (wins_eq hp hq ht hr).mp (by nlinarith), I, hI, rfl, rfl⟩
  · obtain ⟨bound, sharp⟩ := core n t r p ht' e hp hq hr (up A) (up B)
      (ha.mono (sub_up A)) (hb.mono (sub_up B)) (up_inc A) (up_inc B) h.upward
    obtain ⟨a,ea⟩ := measure_up hp hp' A
    obtain ⟨b,eb⟩ := measure_up hp hp' B
    have pa := measure_pos hp hp' ha
    have pb := measure_pos hp hp' hb
    have first := mul_le_mul_of_nonneg_right a pb.le
    have second := mul_le_mul_of_nonneg_left b (pa.le.trans a)
    refine ⟨first.trans (second.trans bound), fun eq => ?_⟩
    have e1 := ea (mul_right_cancel₀ pb.ne' (le_antisymm first (second.trans (bound.trans eq.ge))))
    have e2 := eb (mul_left_cancel₀ (pa.trans_le a).ne'
      (le_antisymm second (bound.trans (eq.ge.trans first))))
    rw [e1,e2] at eq ⊢
    exact sharp eq
end LST
