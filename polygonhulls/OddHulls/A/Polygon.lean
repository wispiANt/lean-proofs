module

public import OddHulls.A.Labels
public import Chains.Insert

/-! The hull of a one-sided animal is a polygon of `𝒫_m`. The corners are renumbered so that the closing hull side
is the last one. Then the cuts of the path show that cell numbers increase. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set Relation
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

section
variable {k n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ}

theorem positive_shift {Q : ℕ → Point} (hQ : EvenHulls.Fan.Positive Q M) (hM : 0 < M) (s : ℕ) :
    EvenHulls.Fan.Positive (fun a => Q ((a + s) % M)) M := by
  intro a b c hab hbc hc
  have hs := Nat.mod_lt s hM
  have e : ∀ a < M, a + s % M < M ∧ (a + s) % M = a + s % M ∨ M ≤ a + s % M ∧ (a + s) % M = a + s % M - M := by
    intro a ha
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
    rcases Nat.lt_or_ge (a + s % M) M with h | h
    · exact .inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact .inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  have ea := e a (by omega)
  have eb := e b (by omega)
  have ec := e c hc
  change 0 < EvenHulls.Fan.turn (Q ((a + s) % M)) (Q ((b + s) % M)) (Q ((c + s) % M))
  clear e
  generalize (a + s) % M = i at *
  generalize (b + s) % M = j at *
  generalize (c + s) % M = l at *
  generalize s % M = s at *
  have : i < j ∧ j < l ∧ l < M ∨ j < l ∧ l < i ∧ i < M ∨ l < i ∧ i < j ∧ j < M := by omega
  rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hQ i j l h1 h2 h3
  · rw [EvenHulls.Fan.cyclic]; exact hQ j l i h1 h2 h3
  · rw [← EvenHulls.Fan.cyclic]; exact hQ l i j h1 h2 h3

/-- Hull corners may be numbered from any of them. -/
theorem Corners.shift (C : Corners k P σ M x p) (s : ℕ) :
    Corners k P σ M (fun a => x ((a + s) % M)) (fun a => p ((a + s) % M)) := by
  have hM : 0 < M := by have := C.three; omega
  have lt : ∀ a, (a + s) % M < M := fun a => Nat.mod_lt _ hM
  refine ⟨C.three, ?_, fun g _ => C.index _ (lt g).le, ?_, ?_, fun g _ i hi => C.owner _ (lt g) i hi⟩
  · simp
  · exact positive_shift (Q := corner k P x p) C.convex hM s
  · refine (congrArg (convexHull ℝ) ?_).trans C.hull
    apply subset_antisymm
    · rintro _ ⟨a, -, rfl⟩; exact ⟨_, lt a, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      have ha : a < M := ha
      have hs := Nat.mod_lt s hM
      refine ⟨(a + (M - s % M)) % M, Nat.mod_lt _ hM, ?_⟩
      have : ((a + (M - s % M)) % M + s) % M = a := by
        have hd := Nat.div_add_mod s M
        rw [Nat.mod_add_mod, show a + (M - s % M) + s = a + M * (s / M + 1) by rw [Nat.mul_add]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp only [corner, this]

theorem hull2_sum (C : Corners k P σ M x p) :
    hull2 k P σ = ∑ g ∈ Finset.range M, det (corner k P x p g) (corner k P x p (g + 1)) := by
  rw [hull2, ← C.hull, EvenHulls.Fan.closed_area C.three C.convex (by unfold corner; rw [C.closed.1, C.closed.2])]
  ring

end

/-! ### Shoelace sums of lists -/

theorem chain_range (f : ℕ → Point) (n : ℕ) :
    Chains.chain ((List.range (n + 1)).map f) = ∑ i ∈ Finset.range n, det (f i) (f (i + 1)) := by
  induction n with
  | zero => simp [Chains.chain]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.append_assoc, List.map_singleton, List.map_singleton, List.singleton_append, Chains.chain_append]
    simp [Chains.chain, Chains.det, det]

theorem area2_range (f : ℕ → Point) {M : ℕ} (hM : 0 < M) (hc : f M = f 0) :
    Chains.area2 ((List.range M).map f) = ∑ i ∈ Finset.range M, det (f i) (f (i + 1)) := by
  rw [← chain_range, List.range_succ, List.map_append, List.map_singleton, hc]
  obtain ⟨M, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [List.range_succ_eq_map]; rfl

/-! ### Rotation by `-a` -/

def rot (a : ℝ) (X : Point) : Point := (cos a * X.1 + sin a * X.2, cos a * X.2 - sin a * X.1)

theorem rot_unit (a x : ℝ) : rot a (unit x) = unit (x - a) := by
  ext <;> simp only [rot, unit, cos_sub, sin_sub] <;> ring

theorem rot_add (a : ℝ) (X Y : Point) : rot a (X + Y) = rot a X + rot a Y := by ext <;> simp [rot] <;> ring
theorem rot_smul (a c : ℝ) (X : Point) : rot a (c • X) = c • rot a X := by ext <;> simp [rot] <;> ring

theorem rot_det (a : ℝ) (X Y : Point) : det (rot a X) (rot a Y) = det X Y := by
  simp only [rot, det]; linear_combination (X.1 * Y.2 - X.2 * Y.1) * sin_sq_add_cos_sq a

theorem rot_sub (a : ℝ) (X Y : Point) : rot a (X - Y) = rot a X - rot a Y := by ext <;> simp [rot] <;> ring

/-! ### The path -/

section
variable {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {o : Equiv.Perm (Fin (m + 1))} {d : Fin m → ℤ}

theorem path_tree (H : ∀ i : Fin m, Step k P σ (o i.castSucc) (d i) (o i.succ)) :
    Tree (fun i => o i.castSucc) (fun i => o i.succ) d k P σ := by
  refine ⟨H, ?_⟩
  let R := fun i j => ∃ e : Fin m, (o e.castSucc = i ∧ o e.succ = j) ∨ (o e.castSucc = j ∧ o e.succ = i)
  have sym : ∀ i j, R i j → R j i := fun i j ⟨e, h⟩ => ⟨e, h.symm⟩
  have a1 : ∀ i : Fin (m + 1), ReflTransGen R (o 0) (o i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨i, .inl ⟨rfl, rfl⟩⟩
  have a2 : ∀ i : Fin (m + 1), ReflTransGen R (o i) (o 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact (ReflTransGen.single (sym _ _ ⟨i, .inl ⟨rfl, rfl⟩⟩)).trans ih
  intro i j
  have := (a2 (o.symm i)).trans (a1 (o.symm j))
  rwa [o.apply_symm_apply, o.apply_symm_apply] at this

/-- Step `e` of a path leaves the cells after it on one side. -/
theorem path_far (T : Tree (fun i => o i.castSucc) (fun i => o i.succ) d k P σ) (e : Fin m) (i : Fin (m + 1)) :
    Far (fun i => o i.castSucc) (fun i => o i.succ) e (o i) ↔ e.val < i.val := by
  have H : Linked (fun i => o i.castSucc) (fun i => o i.succ) := T.linked
  have st : ∀ f : Fin m, f ≠ e → (Far (fun i => o i.castSucc) (fun i => o i.succ) e (o f.castSucc) ↔
      Far (fun i => o i.castSucc) (fun i => o i.succ) e (o f.succ)) := fun f hf => far_congr hf (.inl ⟨rfl, rfl⟩)
  constructor
  · intro h
    by_contra! hle
    suffices ∀ n (hn : n ≤ e.val), i.val ≤ n → Far (fun i => o i.castSucc) (fun i => o i.succ) e (o ⟨n, by omega⟩) from
      not_far_u H e (this e.val le_rfl hle)
    intro n
    induction n with
    | zero => intro _ h0; rwa [show i = ⟨0, by omega⟩ from Fin.ext (by simpa using h0)] at h
    | succ n ih =>
      intro hn h0
      rcases h0.lt_or_eq with h1 | h1
      · exact (st ⟨n, by omega⟩ (fun h' => by have := congrArg Fin.val h'; simp at this; omega)).mp
          (ih (by omega) (by omega))
      · rwa [show i = ⟨n + 1, by omega⟩ from Fin.ext h1] at h
  · intro h
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => simp at h
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
      · exact (st ⟨n, by omega⟩ (fun h' => by have := congrArg Fin.val h'; simp at this; omega)).mp (ih (by omega) h1)
      · rw [show (⟨n + 1, hn⟩ : Fin (m + 1)) = e.succ from Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact far_v (u := fun i => o i.castSucc) (v := fun i => o i.succ) e

end

theorem polygon : Target.polygon := by
  rintro k m P σ hk ho A ⟨o, M, x₀, p₀, g, H, C₀, hg, h1, h2⟩
  have h3 := C₀.three
  choose d hd using H
  have C := Corners.shift C₀ (g + 1)
  set x : ℕ → Fin (m + 1) := fun a => x₀ ((a + (g + 1)) % M) with hx
  set p : ℕ → ℤ := fun a => p₀ ((a + (g + 1)) % M) with hp
  have x0 : x 0 = o 0 := by
    simp only [hx, zero_add]
    rcases Nat.lt_or_ge (g + 1) M with h | h
    · rw [Nat.mod_eq_of_lt h, h2]
    · obtain rfl : M = g + 1 := by omega
      rw [Nat.mod_self, ← C₀.closed.1, h2]
  have x1 : x (M - 1) = o (Fin.last m) := by
    simp only [hx]; rw [show M - 1 + (g + 1) = g + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hg, h1]
  have T := path_tree hd
  obtain ⟨a, b, ε, W⟩ := labels k m P σ _ _ d M x p hk ho A T C
  -- cell numbers increase
  have mono : ∀ i j, i ≤ j → j < M → o.symm (x i) ≤ o.symm (x j) := by
    intro i j hij hj
    by_contra! hlt
    have hjm := (o.symm (x i)).isLt
    let e : Fin m := ⟨(o.symm (x j)).val, by have : (o.symm (x j)).val < (o.symm (x i)).val := hlt; omega⟩
    have far : ∀ l, Far (fun i => o i.castSucc) (fun i => o i.succ) e (x l) ↔ e.val < (o.symm (x l)).val := fun l => by
      rw [← path_far T e, o.apply_symm_apply]
    have f0 : ¬ Far (fun i => o i.castSucc) (fun i => o i.succ) e (x 0) := by rw [far, x0]; simp
    have c1 := W.cut e (M - 1) (by omega)
    have c2 := W.cut e i (by omega)
    have c3 := W.cut e j hj.le
    have f1 := (far (M - 1)).mpr (by rw [x1]; simp)
    have f2 := (far i).mpr hlt
    have f3 : ¬ Far (fun i => o i.castSucc) (fun i => o i.succ) e (x j) := by rw [far]; exact lt_irrefl _
    have g1 : a e < M - 1 ∧ M - 1 ≤ b e := by tauto
    have g2 : a e < i ∧ i ≤ b e := by tauto
    have g3 : ¬ (a e < j ∧ j ≤ b e) := by tauto
    omega
  -- the word, in a frame turned by the type of the first cell
  set s := σ (o 0)
  let h : ℕ → ℤ := fun i => if hi : i < m then d ⟨i, hi⟩ - s else i
  have hh : ∀ i (hi : i < m), h i = d ⟨i, hi⟩ - s := fun i hi => by simp [h, hi]
  have par : ∀ i : Fin (m + 1), (σ (o i) - s - i.val) % 2 = 0 := by
    intro i
    induction i using Fin.induction with
    | zero => simp [s]
    | succ i ih => have := (hd i).2.1; simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  have cen : ∀ i : Fin (m + 1), Chains.centre k h i = rot (s * ang k) (P (o i) - P (o 0)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp [Chains.centre, rot]; rfl
    | succ i ih =>
      rw [Fin.val_succ, Chains.centre_succ]
      rw [Fin.val_castSucc] at ih
      rw [ih, hh i i.isLt, (hd i).2.2, add_sub_right_comm, rot_add, rot_unit]
      push_cast; rw [sub_mul]; rfl
  let lab : ℕ → Chains.Label := fun a => ((o.symm (x a)).val, p a - s)
  have pos : ∀ a, Chains.pos k h (lab a) = rot (s * ang k) (corner k P x p a - P (o 0)) := by
    intro a
    simp only [Chains.pos, lab]
    rw [cen, o.apply_symm_apply, corner, add_sub_right_comm, rot_add, rot_smul, rot_unit]
    push_cast; rw [sub_mul]; rfl
  refine ⟨h, (List.range M).map lab, ⟨?_, ?_, ?_, by simpa using h3, ?_⟩, ?_⟩
  · intro i hi
    have a1 := par ⟨i, by omega⟩
    have a2 := (hd ⟨i, hi⟩).1
    simp only [Fin.castSucc_mk] at a2
    rw [hh i hi]; simp only at a1; omega
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have ha := List.mem_range.mp ha
    refine ⟨Nat.lt_succ_iff.mp (o.symm (x a)).isLt, ?_⟩
    have a1 := par (o.symm (x a))
    rw [o.apply_symm_apply] at a1
    have a2 := C.index a ha.le
    simp only [Chains.Corner, lab]; omega
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := M)).imp_of_mem fun _ hb hab => mono _ _ hab.le (List.mem_range.mp hb)
  · intro a b c hs
    obtain ⟨l, hl, hl'⟩ := List.sublist_map_iff.mp hs
    match l, hl' with
    | [i, j, u], hl' =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl'
      obtain ⟨rfl, rfl, rfl⟩ := hl'
      have hp := (List.pairwise_lt_range (n := M)).sublist hl
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hu := List.mem_range.mp (hl.subset (show u ∈ [i, j, u] by simp))
      have := C.convex i j u (hp.1 j (.inl rfl)) (hp.2.1 u rfl) hu
      rw [pos, pos, pos]
      unfold Chains.turn
      rw [← rot_sub, ← rot_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact lt_of_lt_of_eq this (rot_det _ _ _).symm
  · rw [Chains.value, List.map_map, show Chains.pos k h ∘ lab = fun a => rot (s * ang k) (corner k P x p a - P (o 0)) from
      funext pos, area2_range _ (by omega) (by simp only [corner, C.closed.1, C.closed.2]), hull2_sum C]
    have t0 : ∑ a ∈ Finset.range M, (det (P (o 0)) (corner k P x p (a + 1)) - det (P (o 0)) (corner k P x p a)) = 0 := by
      rw [Finset.sum_range_sub fun a => det (P (o 0)) (corner k P x p a)]
      simp only [corner, C.closed.1, C.closed.2, sub_self]
    have e : ∀ a, det (rot (s * ang k) (corner k P x p a - P (o 0))) (rot (s * ang k) (corner k P x p (a + 1) - P (o 0))) =
        det (corner k P x p a) (corner k P x p (a + 1)) -
          (det (P (o 0)) (corner k P x p (a + 1)) - det (P (o 0)) (corner k P x p a)) := fun a => by
      rw [rot_det]; simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_sub_distrib, t0, sub_zero]

end OddHulls.A
