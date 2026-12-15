module

public import Brualdi.Consequences

@[expose] public section

namespace BipartiteFeedback

open Finset
variable {r c : ℕ}

/-- Complete constant lengths on a graph of girth at least six. Add virtual
arcs of cost 1−2/g, increasing the reverse of an actual arc to 1−1/g.
Complementarity then distinguishes actual arcs from all other pairs. -/
private theorem strict_completion {V : Type} (A : V → V → Prop)
    (hloop : ∀ u, ¬ A u u) (g : ℕ) (hg : 6 ≤ g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → V), 2 ≤ n → v n = v 0 →
      Set.InjOn v (Set.Iio n) → (∀ t < n, A (v t) (v (t+1))) → g ≤ n) :
    ∃ p : V → V → ℝ, (∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) ∧
      (∀ u v, p u v + p v u = 1) ∧ (∀ u v w, p u w ≤ p u v + p v w) ∧
      (∀ u v, A u v → p u v = (g : ℝ)⁻¹) ∧ (∀ u v, p u v ≤ (g : ℝ)⁻¹ → A u v) := by
  classical
  let a := (g : ℝ)⁻¹
  have hg' : (6 : ℝ) ≤ g := by exact_mod_cast hg
  have hpos : (0 : ℝ) < g := by linarith
  have ha : 0 < a := inv_pos.mpr hpos
  have h6 : 6 * a ≤ 1 := by
    rw [show a = (g : ℝ)⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  let L (u v : V) := if A u v then a else if A v u then 1-a else 1-2*a
  have hmin (u v) : a ≤ L u v := by unfold L; split_ifs <;> linarith
  have hvirt (u v) (h : ¬ A u v) : 1-2*a ≤ L u v := by
    simp only [L, ite_eq_right h]
    split <;> linarith
  have hbound (n : ℕ) (v : ℕ → V) (hn : 2 ≤ n) (hv : v n = v 0)
      (hi : Set.InjOn v (Set.Iio n)) (_ : ∀ t < n, v t ≠ v (t+1)) :
      1 ≤ ∑ t ∈ range n, L (v t) (v (t+1)) := by
    by_cases harc : ∀ t < n, A (v t) (v (t+1))
    · have hgn : (g : ℝ) ≤ n := by exact_mod_cast hcycle n v hn hv hi harc
      have hle : 1 ≤ ∑ _t ∈ range n, a := by
        simpa [a, div_eq_mul_inv] using (one_le_div hpos).2 hgn
      exact hle.trans (sum_le_sum fun _ _ => hmin _ _)
    by_cases h2 : n = 2
    · subst n
      simp only [sum_range_succ, sum_range_zero, zero_add, hv]
      have hnot : ¬ (A (v 0) (v 1) ∧ A (v 1) (v 0)) := by
        rintro ⟨h, h'⟩
        apply harc
        intro t ht
        interval_cases t
        · exact h
        · simpa [hv] using h'
      unfold L
      split_ifs <;> first | linarith | tauto
    push Not at harc
    obtain ⟨j, hj, hnj⟩ := harc
    have hdiff := single_le_sum (f := fun t => L (v t) (v (t+1)) - a)
      (fun t _ => sub_nonneg.mpr (hmin _ _)) (mem_range.mpr hj)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range] at hdiff
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith only [hdiff, hvirt _ _ hnj, mul_le_mul_of_nonneg_right hn' ha.le]
  obtain ⟨p, hp, hs, ht, hd⟩ := complete_lengths (A := fun u v => u ≠ v)
    (L := L) (fun _ h => h rfl) (fun u v _ => ha.le.trans (hmin u v)) hbound
  refine ⟨p, hp, hs, ht, ?_, ?_⟩
  · intro u v huv
    have hne : u ≠ v := by rintro rfl; exact hloop _ huv
    have h1 := hd u v hne
    have h2 := hd v u hne.symm
    simp only [L, ite_eq_left huv] at h1 h2
    change p u v = a
    split at h2 <;> linarith only [h1, h2, h6, ha, hs u v]
  · intro u v huv
    change p u v ≤ a at huv
    by_contra h
    by_cases he : v = u
    · subst v; linarith only [hs u u, huv, h6]
    have h2 := hd v u he
    simp only [L, ite_eq_right h] at h2
    split at h2 <;> linarith only [h2, huv, hs u v, h6, ha]

private theorem tight_sum {ι : Type} {S : Finset ι} {f h : ι → ℝ}
    (hle : ∀ i ∈ S, f i ≤ h i) (hs : ∑ i ∈ S, h i ≤ ∑ i ∈ S, f i)
    (i : ι) (hi : i ∈ S) : h i ≤ f i := by
  by_contra! hlt
  exact (sum_lt_sum hle ⟨i, hi, hlt⟩).not_ge hs

private theorem tight_square (S : Finset (Fin r)) (f : Fin r → Fin r → ℝ)
    (hn : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j + f j i = 1) :
    (S.card : ℝ)^2 ≤ 2 * ∑ i ∈ S, ∑ j, f i j ∧
    (2 * ∑ i ∈ S, ∑ j, f i j ≤ (S.card : ℝ)^2 →
      ∀ i ∈ S, ∀ j ∉ S, f i j = 0) := by
  have hid : (S.card : ℝ)^2 = 2 * ∑ i ∈ S, ∑ j ∈ S, f i j := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by simp [hs, sq]
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (s := S) (t := S) (f := fun i j => f j i), two_mul]
  have hsub (i) (_ : i ∈ S) : ∑ j ∈ S, f i j ≤ ∑ j, f i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hn i j)
  rw [hid]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum hsub) (by norm_num), ?_⟩
  intro he i hi j hj
  have h := tight_sum hsub (le_of_mul_le_mul_left he (by norm_num)) i hi
  have hins := sum_le_sum_of_subset_of_nonneg (f := f i)
    (subset_univ (insert j S)) (fun t _ _ => hn i t)
  rw [sum_insert hj] at hins
  linarith only [h, hins, hn i j]

/-- In the sharp case, slacks discarded from either square sum vanish
individually, including those whose witness is outside both neighborhoods. -/
theorem zero_discarded_slack (P N : Fin c → Finset (Fin r))
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1)
    (hs : ∀ u v, p u v + p v u = 1)
    (ht : ∀ u v w, p u w ≤ p u v + p v w)
    (heq : 2 * (r : ℝ) * (totalLength P N p + imbalance P N) ≤
      ∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) :
    ∀ x, (∀ i ∈ P x, ∀ j ∉ P x,
      p (.inl i) (.inr x) + p (.inr x) (.inl j) = p (.inl i) (.inl j)) ∧
      (∀ i ∈ N x, ∀ j ∉ N x,
      p (.inr x) (.inl i) + p (.inl i) (.inl j) = p (.inr x) (.inl j)) := by
  let s (u v : Fin r ⊕ Fin c) (w : Fin r) := p u v + p v (.inl w) - p u (.inl w)
  have hn (u v) (w : Fin r) : 0 ≤ s u v w := sub_nonneg.mpr (ht _ _ _)
  have hP (x : Fin c) := tight_square (P x) (fun i => s (.inl i) (.inr x))
    (fun _ _ => hn _ _ _) (by
      intro i j
      dsimp [s]
      linarith only [hs (.inl i) (.inr x), hs (.inl j) (.inr x), hs (.inl i) (.inl j)])
  have hN (x : Fin c) := tight_square (N x) (fun i => s (.inr x) (.inl i))
    (fun _ _ => hn _ _ _) (by
      intro i j
      dsimp [s]
      linarith only [hs (.inl i) (.inl j)])
  have htot : 2 * totalLength P N (fun u v => ∑ w, s u v w) ≤
      ∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2) := by
    apply le_trans _ heq
    calc
      _ = 2 * ∑ w, totalLength P N (fun u v => s u v w) := by
        unfold totalLength
        conv_rhs => rw [sum_comm]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib]
        exact congrArg₂ (· + ·) sum_comm sum_comm
      _ ≤ 2 * ∑ _w : Fin r, (totalLength P N p + imbalance P N) := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun w _ => gradient_le P N p (fun z => p z (.inl w))
            (fun z => hp z (.inl w))) (by norm_num)
      _ = _ := by simp [mul_assoc, mul_add]
  unfold totalLength at htot
  rw [Finset.mul_sum] at htot
  intro x
  have hx := tight_sum (by
    intro y _
    rw [mul_add]
    exact add_le_add (hP y).1 (hN y).1) htot x (mem_univ _)
  rw [mul_add] at hx
  constructor
  · intro i hi j hj
    exact sub_eq_zero.mp ((hP x).2 (by linarith only [hx, (hN x).1]) i hi j hj)
  · intro i hi j hj
    exact sub_eq_zero.mp ((hN x).2 (by linarith only [hx, (hP x).1]) i hi j hj)


/-- A completion normalized so that every actual arc costs one. -/
structure GirthWitness (P N : Fin c → Finset (Fin r)) (g : ℕ) where
  q : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ
  pair : ∀ u v, q u v + q v u = g
  tri : ∀ u v w, q u w ≤ q u v + q v w
  arc : ∀ u v, Arc P N u v → q u v = 1
  detect : ∀ u v, q u v ≤ 1 → Arc P N u v
  zeroP : ∀ x, ∀ i ∈ P x, ∀ j ∉ P x,
    q (.inl i) (.inr x) + q (.inr x) (.inl j) = q (.inl i) (.inl j)
  zeroN : ∀ x, ∀ i ∈ N x, ∀ j ∉ N x,
    q (.inr x) (.inl i) + q (.inl i) (.inl j) = q (.inr x) (.inl j)

/-- Equal girth product forces both the degree and slack equalities. -/
theorem girth_witness (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 6 ≤ g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n)
    (heq : g * (∑ x, ((P x).card + (N x).card)) = 4 * r * c) :
    (∀ x, g * (P x).card = 2 * r) ∧ Nonempty (GirthWitness P N g) := by
  have hdeg (x) : g * (P x).card = 2 * r := by
    have h := girth_equality_regular hr hc P N hrow hcol g (by omega) hcycle heq x
    rw [← hcol x] at h
    rw [← h] at heq
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * c by omega)
    calc
      _ = g * (c * ((P x).card + (P x).card)) := by ring
      _ = _ := by rw [heq]; ring
  have hloop (u) : ¬ Arc P N u u := by cases u <;> simp [Arc]
  obtain ⟨p, hp, hs, ht, harc, hdet⟩ := strict_completion (Arc P N) hloop g hg hcycle
  have hpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsum : 2 * (r : ℝ) * (totalLength P N p + imbalance P N) ≤
      ∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2) := by
    rw [show imbalance P N = 0 by simp [imbalance, hrow, hcol], add_zero,
      totalLength, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h : (g : ℝ) * (P x).card = 2 * (r : ℝ) := by exact_mod_cast hdeg x
    rw [sum_congr (s₂ := P x) rfl (g := fun _ => (g : ℝ)⁻¹)
      (fun i hi => harc (.inl i) (.inr x) hi),
      sum_congr (s₂ := N x) rfl (g := fun _ => (g : ℝ)⁻¹)
      (fun i hi => harc (.inr x) (.inl i) hi)]
    simp only [sum_const, nsmul_eq_mul, ← hcol x, ← h]
    apply le_of_eq
    field_simp
  have hz := zero_discarded_slack P N p hp hs ht hsum
  refine ⟨hdeg, ⟨⟨fun u v => g * p u v, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro u v; rw [← mul_add, hs, mul_one]
  · intro u v w; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (ht u v w) hpos.le
  · intro u v huv; rw [harc u v huv, mul_inv_cancel₀ hpos.ne']
  · intro u v huv
    apply hdet
    apply le_of_mul_le_mul_left _ hpos
    rwa [mul_inv_cancel₀ hpos.ne']
  · intro x i hi j hj; rw [← mul_add, (hz x).1 i hi j hj]
  · intro x i hi j hj; rw [← mul_add, (hz x).2 i hi j hj]

namespace GirthWitness

variable {P N : Fin c → Finset (Fin r)} {g : ℕ}
variable (W : GirthWitness P N g)
include W

private theorem two {u v w} (h : Arc P N u v) (h' : Arc P N v w) :
    W.q u w ≤ 2 := by
  have ht := W.tri u v w
  rw [W.arc _ _ h, W.arc _ _ h'] at ht
  linarith only [ht]

private theorem no_cross (hg : 6 ≤ g) (x y : Fin c) (i j : Fin r)
    (hi : i ∈ N x) (hi' : i ∈ P y) (hj : j ∈ N y) (hj' : j ∈ P x) : False := by
  have h₁ := W.two (u := .inr x) (v := .inl i) (w := .inr y) hi hi'
  have h₂ := W.two (u := .inr y) (v := .inl j) (w := .inr x) hj hj'
  have hg' : (6 : ℝ) ≤ g := by exact_mod_cast hg
  linarith only [hg', h₁, h₂, W.pair (.inr x) (.inr y)]

theorem disjoint (hg : 6 ≤ g) (x : Fin c) : Disjoint (P x) (N x) := by
  exact disjoint_left.mpr fun i hi hj => W.no_cross hg x x i i hj hi hj hi

private theorem differ_P {x y i j} (hi : i ∈ P x) (hi' : i ∈ P y)
    (hj : j ∈ N y) (hj' : j ∉ N x) : j ∈ P x := by
  by_contra h
  apply hj'
  apply W.detect (.inr x) (.inl j)
  have ht := W.two (u := .inl i) (v := .inr y) (w := .inl j) hi' hj
  linarith only [ht, W.zeroP x i hi j h, W.arc (.inl i) (.inr x) hi]

private theorem differ_N {x y i j} (hi : i ∈ N x) (hi' : i ∈ N y)
    (hj : j ∈ P y) (hj' : j ∉ P x) : j ∈ N x := by
  by_contra h
  apply hj'
  apply W.detect (.inl j) (.inr x)
  have ht := W.two (u := .inl j) (v := .inr y) (w := .inl i) hj hi'
  linarith only [ht, W.zeroN x i hi j h, W.arc (.inr x) (.inl i) hi,
    W.pair (.inl j) (.inl i), W.pair (.inl j) (.inr x)]

omit W in
private theorem differing {A B : Finset (Fin r)} (hc : A.card = B.card) (hn : A ≠ B) :
    ∃ i, i ∈ A ∧ i ∉ B := by
  by_contra! h
  exact hn (eq_of_subset_of_card_le (fun _ hi => h _ hi) hc.ge)

/-- Either a shared predecessor or a shared successor forces twin columns. -/
theorem twins (hg : 6 ≤ g) (hcol : ∀ x, (P x).card = (N x).card)
    (hdeg : ∀ x, g * (P x).card = 2 * r) (hr : 0 < r)
    (x y : Fin c) (hover : ∃ i, (i ∈ P x ∧ i ∈ P y) ∨ (i ∈ N x ∧ i ∈ N y)) :
    P x = P y ∧ N x = N y := by
  have hc : (P x).card = (P y).card :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) ((hdeg x).trans (hdeg y).symm)
  have hc' : (N x).card = (N y).card := by rw [← hcol, ← hcol, hc]
  have hp (i) (hi : i ∈ P x) (hi' : i ∈ P y) : N x = N y := by
    by_contra h
    obtain ⟨j,hj,hj'⟩ := differing hc' h
    obtain ⟨l,hl,hl'⟩ := differing hc'.symm (Ne.symm h)
    exact W.no_cross hg x y j l hj (W.differ_P hi' hi hj hj') hl (W.differ_P hi hi' hl hl')
  have hn (i) (hi : i ∈ N x) (hi' : i ∈ N y) : P x = P y := by
    by_contra h
    obtain ⟨j,hj,hj'⟩ := differing hc h
    obtain ⟨l,hl,hl'⟩ := differing hc.symm (Ne.symm h)
    exact W.no_cross hg y x j l (W.differ_N hi' hi hj hj') hj (W.differ_N hi hi' hl hl') hl
  have hx : 0 < (P x).card := by
    by_contra! h
    have hz : (P x).card = 0 := by omega
    have he := hdeg x
    rw [hz, mul_zero] at he
    omega
  obtain ⟨i, hi | hi⟩ := hover
  · have he := hp i hi.1 hi.2
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (N x).card by rwa [← hcol])
    exact ⟨hn j hj (he ▸ hj), he⟩
  · have he := hn i hi.1 hi.2
    obtain ⟨j, hj⟩ := card_pos.mp hx
    exact ⟨he, hp j hj (he ▸ hj)⟩

end GirthWitness


/-- On a shortest cycle, every two-step path between columns has to join
consecutive columns. The complementary cost pays for the return segment. -/
private theorem consecutive {P N : Fin c → Finset (Fin r)} {k : ℕ}
    (W : GirthWitness P N (2*k)) (hk : 3 ≤ k) (b : ℕ → Fin c)
    (hb : b k = b 0) (hs : ∀ t < k, ∃ u, u ∈ N (b t) ∧ u ∈ P (b (t+1)))
    (i j : ℕ) (hi : i < k) (hj : j < k) (v : Fin r)
    (hv : v ∈ N (b i)) (hv' : v ∈ P (b j)) :
    j = i+1 ∨ (i+1 = k ∧ j = 0) := by
  let z : ℕ → (Fin r ⊕ Fin c) := fun t => .inr (b t)
  have step (t) (ht : t < k) : W.q (z t) (z (t+1)) ≤ 2 := by
    obtain ⟨w, hw, hw'⟩ := hs t ht
    exact W.two (v := .inl w) hw hw'
  have path (s t : ℕ) (hst : s < t) (ht : t ≤ k) :
      W.q (z s) (z t) ≤ 2 * ((t : ℝ) - s) := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [Nat.cast_succ]
      rcases eq_or_lt_of_le (show s ≤ t by omega) with he | hlt
      · subst s; linarith only [step t ht]
      · linarith only [W.tri (z s) (z t) (z (t+1)), ih hlt (by omega), step t ht]
  have upper : W.q (z i) (z j) ≤ 2 := W.two (v := .inl v) hv hv'
  have lower := W.pair (z i) (z j)
  push_cast at lower
  have hclose : z k = z 0 := by simp [z, hb]
  rcases lt_trichotomy i j with hlt | he | hgt
  · left
    have hback : W.q (z j) (z i) ≤ 2 * ((k : ℝ) - j + i) := by
      have htail := path j k hj le_rfl
      rw [hclose] at htail
      by_cases h : i = 0
      · subst i; simpa using htail
      · have hstart := path 0 i (by omega) hi.le
        push_cast at hstart
        linarith only [htail, hstart, W.tri (z j) (z 0) (z i)]
    have h : (j : ℝ) ≤ i + 1 := by linarith only [upper, lower, hback]
    have : j ≤ i + 1 := by exact_mod_cast h
    omega
  · subst j
    have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [upper, lower, h]
  · right
    have h : (k : ℝ) + j ≤ i + 1 := by
      linarith only [upper, lower, path j i hgt hi.le]
    have : k + j ≤ i + 1 := by exact_mod_cast h
    omega

/-- Uniform blow-up of the directed 2k-cycle. Indices before k label a
partition of each side. The repeated row block closes the cycle. -/
def UniformBlowup (P N : Fin c → Finset (Fin r)) (k : ℕ) : Prop :=
  ∃ (R : ℕ → Finset (Fin r)) (C : ℕ → Finset (Fin c)),
    R k = R 0 ∧
    (∀ i, ∃! t, t < k ∧ i ∈ R t) ∧ (∀ x, ∃! t, t < k ∧ x ∈ C t) ∧
    (∀ t < k, k * (R t).card = r ∧ k * (C t).card = c) ∧
    (∀ t < k, ∀ x ∈ C t, P x = R t ∧ N x = R (t+1))

private theorem recover_blocks {P N : Fin c → Finset (Fin r)} {k : ℕ}
    (W : GirthWitness P N (2*k)) (hk : 3 ≤ k) (hr : 0 < r)
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (hdeg : ∀ x, 2*k * (P x).card = 2*r) (b : ℕ → Fin c)
    (hb : b k = b 0) (hs : ∀ t < k, ∃ u, u ∈ N (b t) ∧ u ∈ P (b (t+1))) :
    UniformBlowup P N k := by
  let R := fun t => P (b t)
  let C := fun t => univ.filter (fun x => P x = R t)
  have hR : R k = R 0 := by simp [R, hb]
  have hcard (x) : k * (P x).card = r := by
    have h := hdeg x
    rw [Nat.mul_assoc] at h
    omega
  have hpos (x) : (P x).Nonempty := by
    apply card_pos.mp
    have h := hcard x
    by_contra! h0
    rw [show (P x).card = 0 by omega, mul_zero] at h
    omega
  have twins := W.twins (by omega) hcol hdeg hr
  have never (i j : ℕ) (hij : i < j) (hj : j < k) (v) (hi' : v ∈ R i) (hj' : v ∈ R j) :
      False := by
    have he := (twins (b i) (b j) ⟨v, Or.inl ⟨hi', hj'⟩⟩).2
    obtain ⟨u, hu, hu'⟩ := hs i (by omega)
    rw [he] at hu
    have := consecutive W hk b hb hs j (i+1) hj (by omega) u hu hu'
    omega
  have uniq (i j : ℕ) (hi : i < k) (hj : j < k) (v) (hi' : v ∈ R i) (hj' : v ∈ R j) :
      i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (never _ _ h hj v hi' hj').elim
    · exact h
    · exact (never _ _ h hi v hj' hi').elim
  have hRuniv : (range k).biUnion R = univ := by
    apply eq_univ_of_card
    rw [card_biUnion, Fintype.card_fin]
    · calc
        _ = ∑ _i ∈ range k, (R 0).card := by
          refine sum_congr rfl fun i _ => ?_
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
            ((hcard (b i)).trans (hcard (b 0)).symm)
        _ = r := by simp [R, hcard]
    · intro i hi j hj hij
      exact disjoint_left.mpr fun v hi' hj' =>
        hij (uniq i j (mem_range.mp hi) (mem_range.mp hj) v hi' hj')
  have rows (u) : ∃! t, t < k ∧ u ∈ R t := by
    obtain ⟨t, ht, hu⟩ := mem_biUnion.mp (show u ∈ (range k).biUnion R by simp [hRuniv])
    exact ⟨t, ⟨mem_range.mp ht, hu⟩, fun i h => uniq i t h.1 (mem_range.mp ht) u h.2 hu⟩
  have hC (x t) : x ∈ C t ↔ P x = R t := by simp [C]
  have cols (x) : ∃! t, t < k ∧ x ∈ C t := by
    obtain ⟨u,hu⟩ := hpos x
    obtain ⟨t, ⟨ht,hu'⟩, huq⟩ := rows u
    have he := (twins x (b t) ⟨u, Or.inl ⟨hu, hu'⟩⟩).1
    refine ⟨t, ⟨ht, (hC _ _).mpr he⟩, ?_⟩
    intro i hi
    exact huq i ⟨hi.1, by rwa [← (hC _ _).mp hi.2]⟩
  have hnext (i) (hi : i < k) : N (b i) = R (i+1) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨j, ⟨hj,hj'⟩, _⟩ := rows u
      rcases consecutive W hk b hb hs i j hi hj u hu hj' with h | ⟨h,h'⟩
      · rwa [← h]
      · rwa [h, hR, ← h']
    · rw [← hcol]
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
        ((hcard (b (i+1))).trans (hcard (b i)).symm))
  have same (i) (hi : i < k) : (C i).card = (C 0).card := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨u,hu,hu'⟩ := hs i (by omega)
      have hin : univ.filter (fun x => u ∈ P x) = C (i+1) := by
        ext x
        rw [mem_filter, hC, and_iff_right (mem_univ _)]
        exact ⟨fun hx => (twins x _ ⟨u, Or.inl ⟨hx,hu'⟩⟩).1,
          fun hx => by rw [hx]; exact hu'⟩
      have hout : univ.filter (fun x => u ∈ N x) = C i := by
        ext x
        rw [mem_filter, hC, and_iff_right (mem_univ _)]
        refine ⟨fun hx => (twins x _ ⟨u, Or.inr ⟨hx,hu⟩⟩).1, ?_⟩
        intro hx
        obtain ⟨w,hw⟩ := hpos x
        rw [(twins x (b i) ⟨w, Or.inl ⟨hw, by rw [hx] at hw; exact hw⟩⟩).2]
        exact hu
      have h := hrow u
      unfold rowCount at h
      rw [hin, hout] at h
      exact (Nat.cast_injective (R := ℝ) h).trans (ih (by omega))
  have hCuniv : (range k).biUnion C = univ := by
    ext x
    obtain ⟨i, ⟨hi,hx⟩, _⟩ := cols x
    exact iff_of_true (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩) (mem_univ _)
  have hc : c = k * (C 0).card := by
    have h := congrArg Finset.card hCuniv
    rw [card_biUnion, card_univ, Fintype.card_fin] at h
    · refine h.symm.trans ?_
      exact (sum_congr (s₁ := range k) rfl (fun i hi => same i (mem_range.mp hi))).trans (by simp)
    · intro i hi j hj hij
      apply disjoint_left.mpr
      intro x hx hy
      exact hij ((cols x).unique ⟨mem_range.mp hi,hx⟩ ⟨mem_range.mp hj,hy⟩)
  refine ⟨R, C, hR, rows, cols, fun t ht => ⟨hcard _, by rw [same t ht]; exact hc.symm⟩, ?_⟩
  intro t ht x hx
  have he := (hC _ _).mp hx
  obtain ⟨u,hu⟩ := hpos x
  exact ⟨he, ((twins x (b t) ⟨u, Or.inl ⟨hu, by rw [he] at hu; exact hu⟩⟩).2).trans (hnext t ht)⟩

/-- For directed girth at least six, equality forces a uniform blow-up.
No orientation hypothesis is necessary, since the girth excludes digons. -/
theorem girth_equality_blowup (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 6 ≤ g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ t < n, Arc P N (v t) (v (t + 1))) → g ≤ n)
    (heq : g * (∑ x, ((P x).card + (N x).card)) = 4 * r * c) :
    ∃ k, g = 2*k ∧ UniformBlowup P N k := by
  obtain ⟨hdeg, ⟨W⟩⟩ := girth_witness hr hc P N hrow hcol g hg hcycle heq
  have he : 0 < ∑ x, ((P x).card + (N x).card) :=
    Nat.pos_of_mul_pos_left (show 0 < g * _ by rw [heq]; positivity)
  obtain ⟨n, v, hn, hv, hi, ha, hne⟩ := short_cycle_exists hr hc P N hrow hcol he
  rw [← heq] at hne
  have hng := le_antisymm (Nat.le_of_mul_le_mul_right hne he) (hcycle n v hn hv hi ha)
  obtain ⟨k, a, b, hk, _, _, _, hclose, hedges⟩ :=
    extract_cycle P N (W.disjoint hg) n v hn hv hi ha
  have hgk := hng.symm.trans hk
  rw [hgk] at W hdeg hg ⊢
  let f := fun t => if t < k then b t else b 0
  refine ⟨k, rfl, recover_blocks W (by omega) hr hrow hcol hdeg f
    (by simp [f]) ?_⟩
  intro t ht
  refine ⟨a (t+1), by simpa [f, ht] using (hedges t ht).2, ?_⟩
  by_cases h : t+1 < k
  · simpa [f, h] using (hedges (t+1) h).1
  · have he' : t+1 = k := by omega
    rw [he', hclose]
    simpa [f] using (hedges 0 (by omega)).1

/-- The complete equality classification, including the two exceptional
girths. At girth four an arbitrary balanced complete orientation works. -/
theorem girth_equality_iff (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ t < n, Arc P N (v t) (v (t + 1))) → g ≤ n) :
    g * (∑ x, ((P x).card + (N x).card)) = 4 * r * c ↔
    (g = 2 ∧ ∀ x, P x = univ ∧ N x = univ) ∨
    (g = 4 ∧ ∀ x, Disjoint (P x) (N x) ∧ P x ∪ N x = univ) ∨
    (∃ k, 3 ≤ k ∧ g = 2*k ∧ UniformBlowup P N k) := by
  constructor
  · intro heq
    have he : 0 < ∑ x, ((P x).card + (N x).card) :=
      Nat.pos_of_mul_pos_left (show 0 < g * _ by rw [heq]; positivity)
    obtain ⟨n, v, hn, hv, hi, ha, hne⟩ := short_cycle_exists hr hc P N hrow hcol he
    rw [← heq] at hne
    have hng := le_antisymm (Nat.le_of_mul_le_mul_right hne he) (hcycle n v hn hv hi ha)
    have hdeg (x) : g * ((P x).card + (N x).card) = 4*r := by
      have h := girth_equality_regular hr hc P N hrow hcol g hg hcycle heq x
      rw [← h] at heq
      apply Nat.eq_of_mul_eq_mul_right hc
      exact (show g * ((P x).card + (N x).card) * c =
        g * (c * ((P x).card + (N x).card)) by ring).trans heq
    by_cases h2 : g = 2
    · left
      refine ⟨h2, fun x => ?_⟩
      have h := hdeg x
      rw [h2] at h
      have h' := hcol x
      constructor <;> apply eq_univ_of_card <;> rw [Fintype.card_fin] <;> omega
    have hdis (x) : Disjoint (P x) (N x) := by
      apply disjoint_left.mpr
      intro i hip hin
      let w : ℕ → Fin r ⊕ Fin c := fun t => if t = 1 then .inr x else .inl i
      have h : g ≤ 2 := by
        apply hcycle 2 w le_rfl rfl
        · intro s hs t ht hst
          change s < 2 at hs
          change t < 2 at ht
          interval_cases s <;> interval_cases t <;> first | rfl | simp [w] at hst
        · intro t ht
          interval_cases t
          · exact hip
          · exact hin
      omega
    obtain ⟨k, _, _, hk, hk', _⟩ := extract_cycle P N hdis n v hn hv hi ha
    right
    by_cases h4 : g = 4
    · left
      refine ⟨h4, fun x => ⟨hdis x, ?_⟩⟩
      apply eq_univ_of_card
      rw [card_union_of_disjoint (hdis x), Fintype.card_fin]
      have h := hdeg x
      rw [h4] at h
      omega
    · right
      obtain ⟨m, hm, h⟩ := girth_equality_blowup hr hc P N hrow hcol g
        (by omega) hcycle heq
      exact ⟨m, by omega, hm, h⟩
  · intro h
    have hdeg (x) : g * ((P x).card + (N x).card) = 4*r := by
      rcases h with ⟨hg', h⟩ | ⟨hg', h⟩ | ⟨k, _, hg', R, C, _, _, cols, sizes, block⟩
      · rw [hg', (h x).1, (h x).2, card_univ, Fintype.card_fin]
        omega
      · rw [hg', ← card_union_of_disjoint (h x).1, (h x).2, card_univ, Fintype.card_fin]
      · obtain ⟨i, ⟨hi, hx⟩, _⟩ := cols x
        rw [hg', ← hcol, (block i hi x hx).1]
        calc
          _ = 4 * (k * (R i).card) := by ring
          _ = _ := by rw [(sizes i hi).1]
    rw [Finset.mul_sum]
    simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_comm _ _

end BipartiteFeedback
