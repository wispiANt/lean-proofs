module

public import LST.Blocks
public import LST.Cube
public import LST.Curve
public import LST.MainStatement

@[expose] public section

open Finset
namespace LST
variable {n : ℕ} {s : Point n} {i : Fin n} {A B : Family n} {p : ℝ}

theorem star_bound (hp : 0 < p) (hq : p < 1/2) (h : Meets s A B) :
    mass p s B ≤ curve p (mass p s A) := by
  have hp' : p < 1 := by linarith
  have hq' : 0 < 1-p := by linarith
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ha : ∅ ∈ A
    · have hb : ∅ ∉ B := fun hb => by
        simpa using h ∅ (Subset.refl _) ha ∅ (Subset.refl _) hb
      simp [mass, ha, hb, curve]
    · have e : curve p 0 = 1 := by simp [curve, den, hp.ne']
      rw [(mass_zero_iff (A := A) hp hp').mpr (by simpa using ha), e]
      exact (mass_bounds hp hp' _ _).2
  | @insert i s hi ih =>
    have b0 := ih (h.symm.mixed hi).symm
    have b1 := ih (h.mixed hi)
    have x0 := mass_bounds hp hp' s A
    have x1 := mass_bounds hp hp' s (on i A)
    rw [mass_step hi, mass_step hi]
    rcases le_total (mass p s A) (mass p s (on i A)) with e | e
    · exact (add_le_add (mul_le_mul_of_nonneg_left b0 hq'.le)
        (mul_le_mul_of_nonneg_left b1 hp.le)).trans (curve_mix hp hq x0.1 x1.2 e).1
    · refine le_trans ?_ (curve_anti hp hq (by have := x0.1; have := x1.1; positivity)
        (show (1-p)*mass p s A + p*mass p s (on i A) ≤ mass p s A by nlinarith))
      nlinarith only [mul_le_mul_of_nonneg_left (ih h.off) hq'.le,
        mul_le_mul_of_nonneg_left b1 hp.le]

def IsStar (s : Point n) (i : Fin n) (A : Family n) : Prop :=
  ∀ a ⊆ s, a ∈ A ↔ i ∈ a

theorem star_join (hi : i ∉ s) {j : Fin n} (hj : j ∈ s)
    (h0 : IsStar s j A) (h1 : IsStar s j (on i A)) : IsStar (insert i s) j A := by
  intro a ha
  by_cases e : i ∈ a
  · have ne : j ≠ i := fun e => hi (e ▸ hj)
    have hs : a.erase i ⊆ s := by
      intro k hk
      exact (mem_insert.mp (ha (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    simpa [insert_erase e, ne] using h1 _ hs
  · exact h0 a fun k hk => (mem_insert.mp (ha hk)).resolve_left (fun eq => e (eq ▸ hk))

theorem star_new (hp : 0 < p) (hq : p < 1) (e : mass p s A = 0)
    (f : mass p s (on i A) = 1) : IsStar (insert i s) i A := by
  intro a ha
  constructor
  · intro ha'
    by_contra hn
    exact (mass_zero_iff hp hq).mp e a
      (fun k hk => (mem_insert.mp (ha hk)).resolve_left (fun eq => hn (eq ▸ hk))) ha'
  · intro hi
    have hs : a.erase i ⊆ s := fun k hk =>
      (mem_insert.mp (ha (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    simpa [insert_erase hi] using (mass_one_iff hp hq).mp f _ hs

theorem star_rigid (hp : 0 < p) (hq : p < 1/2) (h : Meets s A B)
    (ha : mass p s A = p) (hb : mass p s B = p) :
    ∃ j ∈ s, IsStar s j A ∧ IsStar s j B := by
  have hp' : p < 1 := by linarith
  have hq' : 0 < 1-p := by linarith
  have cp : curve p p = p := by
    rw [curve, div_eq_iff (den_pos hp hq hp.le).ne']
    unfold den
    ring
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    by_cases e : ∅ ∈ A <;> simp [mass, e] at ha <;> linarith
  | @insert i s hi ih =>
    rw [mass_step hi] at ha hb
    have b0 := star_bound hp hq (h.symm.mixed hi).symm
    have b1 := star_bound hp hq (h.mixed hi)
    have x0 := mass_bounds hp hp' s A
    have x1 := mass_bounds hp hp' s (on i A)
    have ord : mass p s A ≤ mass p s (on i A) := by
      by_contra! gt
      have he : p < mass p s A := by nlinarith
      have hle : p ≤ curve p (mass p s A) := by
        linarith only [hb, mul_le_mul_of_nonneg_left (star_bound hp hq h.off) hq'.le,
          mul_le_mul_of_nonneg_left b1 hp.le]
      nlinarith [(curve_product hp hq x0.1 hle).1]
    obtain ⟨bd, sharp⟩ := curve_mix hp hq x0.1 x1.2 ord
    rw [ha, cp] at bd sharp
    have eq := sharp (by linarith only [bd, hb, mul_le_mul_of_nonneg_left b0 hq'.le,
      mul_le_mul_of_nonneg_left b1 hp.le])
    rcases eq with eq | ⟨e0,e1⟩
    · rw [← eq] at ha b0
      have ea : mass p s A = p := by linarith
      rw [ea, cp] at b0 b1
      have eb : mass p s B = p := by
        nlinarith only [hb, b0, mul_le_mul_of_nonneg_left b1 hp.le, hq']
      have eb' : mass p s (on i B) = p := by
        rw [eb] at hb
        exact mul_left_cancel₀ hp.ne' (by linarith : p * mass p s (on i B) = p*p)
      obtain ⟨j,hj,aj,bj⟩ := ih (h.mixed hi) ea eb'
      obtain ⟨k,hk,ak,bk⟩ := ih (h.symm.mixed hi).symm (eq ▸ ea) eb
      have hjk : j = k := by
        have h' := h.off {j} (singleton_subset_iff.mpr hj)
          ((aj _ (singleton_subset_iff.mpr hj)).mpr (mem_singleton_self _))
          {k} (singleton_subset_iff.mpr hk)
          ((bk _ (singleton_subset_iff.mpr hk)).mpr (mem_singleton_self _))
        obtain ⟨a, ha'⟩ := h'
        simpa using (show j = k from (mem_singleton.mp (mem_inter.mp ha').1).symm.trans
          (mem_singleton.mp (mem_inter.mp ha').2))
      subst k
      exact ⟨j, mem_insert_of_mem hj, star_join hi hj aj ak, star_join hi hj bk bj⟩
    · rw [e1] at b0
      simp [curve] at b0
      have eb := le_antisymm b0 (mass_bounds hp hp' s B).1
      rw [eb, mul_zero, zero_add] at hb
      have eb' : mass p s (on i B) = 1 := mul_left_cancel₀ hp.ne' (by rwa [mul_one])
      exact ⟨i, mem_insert_self _ _, star_new hp hp' e0 e1, star_new hp hp' eb eb'⟩

theorem star_product (hp : 0 < p) (hq : p < 1/2) (h : Cross 1 A B) :
    μ p A * μ p B ≤ p^2 ∧ (μ p A * μ p B = p^2 ↔ Common 1 0 A B) := by
  have hm : Meets univ A B := fun a _ ha b _ hb => card_pos.mp (h a ha b hb)
  have result := curve_product hp hq (mass_bounds hp (by linarith) univ A).1
    (star_bound hp hq hm)
  rw [mass_univ, mass_univ] at result
  refine ⟨result.1, fun he => ?_, ?_⟩
  · obtain ⟨ha,hb⟩ := result.2 he
    obtain ⟨j,_,aj,bj⟩ := star_rigid hp hq hm (by simpa) (by simpa)
    have model (C : Family n) (hc : IsStar univ j C) : C = block 1 0 {j} := by
      ext a
      rw [hc a (subset_univ _), mem_block, Nat.add_zero, show 1 = Nat.succ 0 by rfl, Nat.succ_le_iff]
      simp [card_pos, Finset.Nonempty]
    exact ⟨{j}, by simp, model A aj, model B bj⟩
  · rintro ⟨I,hI,rfl,rfl⟩
    rw [block_measure p hI]
    simp [G, H, sq]

theorem wins_one (hq : p < 1/2) (r : ℕ) : Wins p 1 r ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    have : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hlo := h.1
    push_cast at hlo
    nlinarith [hlo, mul_pos (sub_pos.mpr hq) this]
  · rintro rfl
    norm_num [Wins]
    linarith

theorem below_one (r : ℕ) (hp : 0 < p) (hq : p < 1/2) (hr : Wins p 1 r)
    (h : Cross 1 A B) :
    μ p A * μ p B ≤ G p 1 r ^ 2 ∧
    (μ p A * μ p B = G p 1 r ^ 2 ↔ ∃ j, Wins p 1 j ∧ Common 1 j A B) := by
  rw [(wins_one hq r).mp hr]
  simpa [wins_one hq, G, H] using star_product hp hq h
end LST
