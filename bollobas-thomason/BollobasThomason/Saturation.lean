module

public import BollobasThomason.Examples

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical
variable {I : Type*} [Fintype I] {E : I → Finset V} {w : I → ℝ} {k : ℕ}
variable {G : Finset V → Prop} {e B : Finset V}

structure Tight (G : Finset V → Prop) (E : I → Finset V) (w : I → ℝ) (k : ℕ) : Prop where
  hk : 2 ≤ k
  he : ∀ i, k ≤ (E i).card
  hw : ∀ i, 0 ≤ w i
  pw : 0 < ∑ i, w i
  test : ∀ A, G A ↔ target k E w < degree E w A
  np : ¬Pack G k

namespace Tight
variable (t : Tight G E w k)
include t

lemma mono : Monotone G := by
  intro A B sub h
  exact (t.test B).mpr (((t.test A).mp h).trans_le (degree_mono E t.hw sub))

lemma pos : 0 < k := by have := t.hk; omega

lemma size (i : I) : 1 ≤ (E i).card := t.pos.trans_le (t.he i)

lemma empty : ¬G ∅ := by
  rw [t.test]
  simpa [degree] using (target_pos t.pos t.he t.hw t.pw).not_gt

lemma upper (hb : ¬G B) : total G E w B ≤ target k E w := by
  obtain ⟨A,ha,le⟩ := greedy t.mono t.size t.hw B hb
  exact le.trans (not_lt.mp (mt (t.test A).mpr ha))

lemma sat (hb : ¬G B) : total G E w B = target k E w := by
  induction B using Finset.induction_on with
  | empty => exact le_antisymm (t.upper hb) (initial t.mono t.pos t.he t.hw t.np)
  | @insert x B _ ih =>
    have nb : ¬G B := fun a => hb (t.mono (subset_insert _ _) a)
    have eq := ih nb
    apply le_antisymm (t.upper hb)
    by_contra! lt
    apply (total_gain t.mono t.size t.hw B).not_gt
    rw [← sum_const_zero (s := (univ : Finset V)) (M := ℝ)]
    apply sum_lt_sum
    · intro y _
      rw [sub_nonpos,eq]
      apply t.upper
      unfold takePoint
      split <;> assumption
    · exact ⟨x,mem_univ _,by simpa [takePoint,hb,eq] using lt⟩

lemma flat {i : I} (hi : 0 < w i) (hb : ¬G B) : ∑ x, gain G (E i) B x = 0 := by
  have a : ∑ x, (total G E w (takePoint G B x) - total G E w B) = 0 := by
    apply sum_eq_zero
    intro x _
    have h : ¬G (takePoint G B x) := by unfold takePoint; split <;> assumption
    rw [t.sat h,t.sat hb,sub_self]
  unfold total at a
  simp_rw [← sum_sub_distrib, ← mul_sub] at a
  rw [sum_comm] at a
  simp_rw [← mul_sum] at a
  have b := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ =>
    mul_nonneg (t.hw j) (gain_nonneg t.mono (t.size j) B))).mp a i (mem_univ _)
  exact (mul_eq_zero.mp b).resolve_left hi.ne'

lemma D_eq {i : I} (hi : 0 < w i) : (E i).card = (k : ℝ) * D G (E i) ∅ := by
  have a := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
    ((initial_iff t.pos (t.he j) G).mpr (D_lower t.mono t.pos (t.he j) t.np)) (t.hw j))).mp
    (t.sat t.empty).symm i (mem_univ _)
  have b := mul_left_cancel₀ hi.ne' a
  have h : (1 : ℝ) ≤ (E i).card := by exact_mod_cast t.size i
  have p : (0 : ℝ) < k := by exact_mod_cast t.pos
  have u : (0 : ℝ) < (E i).card := by linarith
  simp only [potential, disjoint_empty_right, ite_true, share] at b
  rw [div_eq_div_iff (by linarith) (den_pos h (D_nonneg _ _ _)).ne'] at b
  unfold den at b
  field_simp at b
  nlinarith

lemma D_pos {i : I} (hi : 0 < w i) : 0 < D G (E i) ∅ := by
  have h : (1 : ℝ) ≤ (E i).card := by exact_mod_cast t.size i
  rw [t.D_eq hi] at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (by positivity)

lemma markers_bad {i : I} (hi : 0 < w i) (hb : ¬G B) (d : Disjoint (E i) B)
    (p : 0 < D G (E i) B) {v : V} (hv : v ∈ E i) : ¬G (insert v B) := by
  intro good
  have h := marker_step t.mono (t.size i) d
  rw [t.flat hi hb, mul_zero] at h
  apply h.not_gt
  have hh : (0 : ℝ) < (E i).card := by exact_mod_cast t.size i
  apply mul_pos _ (div_pos p hh)
  apply sub_pos.mpr
  have a : (∑ x ∈ E i, bad G (insert x B)) < ∑ _ ∈ E i, (1 : ℝ) := by
    apply sum_lt_sum
    · intro x _; unfold bad; split <;> simp
    · exact ⟨v,hv,by simp [bad,good]⟩
  simpa using a

lemma single (x : V) : ¬G {x} := by
  by_cases h : ∃ i, 0 < w i ∧ x ∈ E i
  · obtain ⟨i,hi,hx⟩ := h
    exact t.markers_bad hi t.empty (disjoint_empty_right _) (t.D_pos hi) hx
  have z : degree E w {x} = 0 := by
    apply sum_eq_zero
    intro i _
    split
    · rfl
    · rename_i ne
      exact le_antisymm (not_lt.mp fun a => h ⟨i,a,by simpa using ne⟩) (t.hw i)
  rw [t.test,z]
  exact (target_pos t.pos t.he t.hw t.pw).not_gt

lemma outside_eq {i : I} (hi : 0 < w i) (hb : ¬G B) (d : Disjoint (E i) B)
    (p : 0 < D G (E i) B) {x : V} (hx : x ∉ E i) :
    D G (E i) (insert x B) - D G (E i) B =
    den (E i).card (D G (E i) B) * gain G (E i) B x := by
  have a := t.flat hi hb
  have hh : (0 : ℝ) < (E i).card := by exact_mod_cast t.size i
  have s : ∑ y ∈ E i, bad G (insert y B) = ((E i).card : ℝ) := by
    rw [sum_congr rfl (fun y hy => show bad G (insert y B) = 1 by
      simp [bad,t.markers_bad hi hb d p hy])]
    simp
  apply (sum_eq_sum_iff_of_le (s := univ \ E i) (fun y hy =>
    outside_gain t.mono (t.size i) d (mem_sdiff.mp hy).2)).mp _ x
    (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  rw [force_sum, sum_sdiff_eq_sub (subset_univ _), ← mul_sum, a, mul_zero,
    sum_congr (s₁ := E i) rfl (fun y hy => inside_gain (t.size i) d hy), ← sum_mul, s]
  rw [mul_sub, mul_div_cancel₀ _ hh.ne']
  ring

lemma dichotomy {i : I} (hi : 0 < w i) {x : V} (hx : x ∉ E i) :
    D G (E i) {x} = 0 ∨ D G (E i) {x} = D G (E i) ∅ := by
  have a := t.outside_eq hi t.empty (disjoint_empty_right _) (t.D_pos hi) hx
  have hh : (2 : ℝ) ≤ (E i).card := by exact_mod_cast t.hk.trans (t.he i)
  have h : (1 : ℝ) ≤ (E i).card := by linarith
  have h₀ := den_pos h (t.D_pos hi).le
  have h₁ := den_pos h (D_nonneg G (E i) {x})
  simp [gain, takePoint, t.single x, potential, hx] at a
  rw [mul_sub, mul_div_cancel₀ _ h₀.ne', ← mul_div_assoc, sub_left_inj,
    eq_div_iff h₁.ne'] at a
  have b : 0 < 1 - 1 / ((E i).card : ℝ) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have eq : (1 - 1 / ((E i).card : ℝ)) * (D G (E i) {x} *
      (D G (E i) {x} - D G (E i) ∅)) = 0 := by
    unfold den at a
    linarith
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp eq).resolve_left b.ne'

end Tight

def Y (G : Finset V → Prop) (e : Finset V) :=
  (univ \ e).filter fun x => D G e {x} = 0

lemma memY {x : V} : x ∈ Y G e ↔ x ∉ e ∧ D G e {x} = 0 := by simp [Y]

namespace Tight
variable (t : Tight G E w k)
include t

lemma Y_size {i : I} (hi : 0 < w i) : (Y G (E i)).card + 1 = k := by
  have s : ∑ y ∈ E i, bad G (insert y ∅) = ((E i).card : ℝ) := by simp [bad,t.single]
  have a := force_sum G (E i) ∅
  rw [s] at a
  have q (x : V) (hx : x ∈ univ \ E i) :
      D G (E i) (insert x ∅) - D G (E i) ∅ =
      if D G (E i) {x} = 0 then -D G (E i) ∅ else 0 := by
    rcases t.dichotomy hi (mem_sdiff.mp hx).2 with h|h
    · simp [h]
    · simp [h,(t.D_pos hi).ne']
  rw [sum_congr rfl q, ← sum_filter, sum_const, nsmul_eq_mul, t.D_eq hi] at a
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  apply mul_right_cancel₀ (t.D_pos hi).ne'
  unfold Y
  linarith

omit t [Fintype I] in
lemma cross {x y : V} (hx : x ∈ e) (hy : y ∈ Y G e) :
    G {x,y} := by
  have a := (sum_eq_zero_iff_of_nonneg (s := e) (fun v _ =>
    risk_nonneg (bad G) (univ \ e) (insert v {y}) (bad_nonneg G))).mp (memY.mp hy).2 x hx
  have b := exposeFirst (bad G) (univ \ e) (insert x {y})
  rw [a,mul_zero] at b
  by_contra ng
  rw [show bad G (insert x {y}) = 1 by simp [bad,ng]] at b
  have c := sum_nonneg (s := univ \ e) (fun z _ =>
    risk_nonneg (bad G) ((univ \ e).erase z) (insert z (insert x {y})) (bad_nonneg G))
  linarith

lemma closed {i : I} (hi : 0 < w i) {x y : V} (hx : x ∉ E i ∪ Y G (E i))
    (hy : y ∈ E i ∪ Y G (E i)) : ¬G {y,x} := by
  have nx : x ∉ E i := fun h => hx (mem_union_left _ h)
  have p := (D_nonneg G (E i) {x}).lt_of_ne (Ne.symm fun h =>
    hx (mem_union_right _ (memY.mpr ⟨nx,h⟩)))
  have d : Disjoint (E i) {x} := by simpa
  rcases mem_union.mp hy with h|h
  · exact t.markers_bad hi (t.single x) d p h
  intro g
  have a := t.outside_eq hi (t.single x) d p (memY.mp h).1
  simp [gain,takePoint,g] at a
  have b := D_anti G (E i) t.mono (show ({y} : Finset V) ⊆ {y,x} by simp)
  rw [(memY.mp h).2] at b
  linarith
end Tight
end BollobasThomason
