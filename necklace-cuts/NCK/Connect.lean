module

public import NCK.Family
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Batteries.Data.List.Lemmas
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Real words: flipping sequences exist, and each of them extends to a run. -/

namespace NecklaceCuts

theorem countP_finRange {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun x => decide (p x)) = (Finset.univ.filter p).card := by
  rw [List.countP_eq_length_filter]; rfl

theorem cost_cuts : ∀ (n : ℕ) (r : Fin (n + 1) → Bool),
    cost (r 0) (List.ofFn r) (r (Fin.last n)) = cuts r := by
  intro n
  induction n with
  | zero =>
    intro r
    have h0 : cuts r = 0 := by
      rw [cuts, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x _ ⟨h, _⟩
      have := x.isLt
      omega
    rw [h0, List.ofFn_succ, List.ofFn_zero, cost, cost, df_self]
    exact (Nat.zero_add _).trans (df_self _)
  | succ n ih =>
    intro r
    have h := ih fun i => r i.succ
    rw [List.ofFn_succ, cost, df_self, Nat.zero_add]
    have h1 : cuts r = cuts (fun i => r i.succ) + df (r 0) (r 1) := by
      unfold cuts
      rw [Fin.card_filter_univ_succ]
      have h2 : (∃ h : (0 : Fin (n + 2)).val + 1 < n + 1 + 1, r 0 ≠ r ⟨(0 : Fin (n + 2)).val + 1, h⟩) ↔
          r 0 ≠ r 1 := ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
      have h3 : ∀ i : Fin (n + 1), (∃ h : i.succ.val + 1 < n + 1 + 1, r i.succ ≠ r ⟨i.succ.val + 1, h⟩) ↔
          ∃ h : i.val + 1 < n + 1, r i.succ ≠ r (Fin.succ ⟨i.val + 1, h⟩) := fun i =>
        ⟨fun ⟨h, e⟩ => ⟨by simpa using h, e⟩, fun ⟨h, e⟩ => ⟨by simpa using h, e⟩⟩
      simp only [h2, h3]
      by_cases h : r 0 = r 1 <;> simp [df, h]
    rw [h1, ← h, List.ofFn_succ, cost, cost, ← Fin.succ_last]
    have : df (r (Fin.succ 0)) (r (Fin.succ 0)) = 0 := df_self _
    rw [this, show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl]
    omega

section
variable {n m : ℕ} {a b : Fin m → Fin n}

theorem flipRow_a (h : Function.Bijective (Sum.elim a b)) (t : ℕ) (i : Fin m) :
    flipRow a b t (a i) = decide (t ≤ i.val) := by
  have h1 : ∀ j, a i = a j ↔ j = i := fun j =>
    ⟨fun e => (Sum.inl.inj (h.1 (a₁ := .inl i) (a₂ := .inl j) e)).symm, fun e => by rw [e]⟩
  have h2 : ∀ j, a i ≠ b j := fun j e => nomatch h.1 (a₁ := .inl i) (a₂ := .inr j) e
  simp [flipRow, h1, h2]

theorem flipRow_b (h : Function.Bijective (Sum.elim a b)) (t : ℕ) (i : Fin m) :
    flipRow a b t (b i) = decide (i.val < t) := by
  have h1 : ∀ j, b i = b j ↔ j = i := fun j =>
    ⟨fun e => (Sum.inr.inj (h.1 (a₁ := .inr i) (a₂ := .inr j) e)).symm, fun e => by rw [e]⟩
  have h2 : ∀ j, b i ≠ a j := fun j e => nomatch h.1 (a₁ := .inr i) (a₂ := .inl j) e
  simp [flipRow, h1, h2]

theorem bead_cases (h : Function.Bijective (Sum.elim a b)) (x : Fin n) :
    (∃ i, x = a i) ∨ ∃ i, x = b i := by
  obtain ⟨i | i, rfl⟩ := h.2 x
  exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]

/-- The letters of a bead along a flipping sequence extend to a signal. -/
theorem bead_signal (h : Function.Bijective (Sum.elim a b)) (x : Fin n) :
    ∃ τ : ℤ, ∀ t : ℕ, t ≤ m → flipRow a b t x = decide (((t : ℤ) - τ) / (m : ℤ) % 2 = 0) := by
  rcases bead_cases h x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨(i : ℤ) + 1 - m, fun t ht => ?_⟩
    have hi := i.isLt
    have hm : (0 : ℤ) < m := by omega
    rw [flipRow_a h, decide_eq_decide]
    by_cases hti : t ≤ i.val
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp [hti]
    · have : ((t : ℤ) - ((i : ℤ) + 1 - m)) / (m : ℤ) = 1 := by
        rw [Int.ediv_eq_iff_of_pos hm]; omega
      rw [this]; simp [hti]
  · refine ⟨(i : ℤ) + 1, fun t ht => ?_⟩
    have hi := i.isLt
    have hm : (0 : ℤ) < m := by omega
    rw [flipRow_b h, decide_eq_decide]
    by_cases hti : i.val < t
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp [hti]
    · have : ((t : ℤ) - ((i : ℤ) + 1)) / (m : ℤ) = -1 := by
        rw [Int.ediv_eq_iff_of_pos hm]; omega
      rw [this]; simp [hti]

end

/-- A property invariant under shifts by `T` holds at `t % T` iff it holds at `t`. -/
theorem shift_all {T : ℤ} (P : ℤ → Prop) (hP : ∀ t, P (t + T) ↔ P t) (t : ℤ) :
    P (t % T) ↔ P t := by
  have key : ∀ n : ℕ, ∀ t, P (t + n * T) ↔ P t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih => intro t; rw [← ih t, ← hP (t + n * T)]; push_cast; ring_nf
  have e := Int.emod_add_ediv_mul t T
  rcases Int.le_total 0 (t / T) with h0 | h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn] at e
    rw [← key n, e]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.2 h0)
    have e' : t % T = t + n * T := by rw [← hn]; linarith
    rw [e', key]

theorem fair_not {γ : Type*} [DecidableEq γ] (P : List (γ × Bool)) :
    Fair (P.map fun b => (b.1, !b.2)) ↔ Fair P := by
  unfold Fair
  refine forall_congr' fun c => ?_
  simp only [List.countP_map, Function.comp_def, Bool.not_eq_true', Bool.not_eq_false']
  exact eq_comm

/-- **Lower bound.** A word of level `(α, β)` with `k` colours needs `k + min α (β + 1)` cuts. -/
theorem lower_bound {α : Type*} [DecidableEq α] {N : List α} {k A B : ℕ} {z : Bool → List Bool}
    (g : Good N k A B z) {r : ℕ} (h : HasFlipping N r) : k + min A (B + 1) ≤ r := by
  obtain ⟨m, a, b, ⟨bij, fair⟩, hr⟩ := h
  have hn : 0 < N.length := List.length_pos_iff.2 g.min.ne
  have hm : 0 < m := by
    rcases bead_cases bij ⟨0, hn⟩ with ⟨i, _⟩ | ⟨i, _⟩ <;> exact i.pos
  have hT : (0 : ℤ) < m := by exact_mod_cast hm
  choose τ hτ using bead_signal bij
  let s : Fin N.length → ℤ → Bool := fun x t => decide ((t - τ x) / (m : ℤ) % 2 = 0)
  have hs : ∀ x, Signal m (s x) := fun x => ⟨τ x, fun _ => rfl⟩
  have hst : ∀ x, ∀ t : ℕ, t ≤ m → s x t = flipRow a b t x := fun x t ht => (hτ x t ht).symm
  let R : List (α × (ℤ → Bool)) := (List.finRange N.length).map fun x => (N.get x, s x)
  have hsig : ∀ b ∈ R, Signal m b.2 := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hb
    exact hs x
  have hR : R.map Prod.fst = N := by
    simp only [R, List.map_map, Function.comp_def]
    exact List.map_get_finRange N
  have small : ∀ t : ℤ, ∃ t' : ℕ, t' < m ∧ t % m = t' := fun t => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg t hT.ne')
    have := Int.emod_lt_of_pos t hT
    exact ⟨n, by omega, hn⟩
  have hrun : Run m R := by
    refine ⟨fun t => ?_, hsig, fun t => ?_⟩
    · rw [← shift_all (fun t => Fair (snap R t)) (fun t => by
        rw [← fair_not (snap R t)]
        have : snap R (t + m) = (snap R t).map fun b => (b.1, !b.2) := by
          simp only [snap, List.map_map]
          exact List.map_congr_left fun b hb => by simp [(hsig b hb).anti hT t]
        rw [this])]
      obtain ⟨t', h1, h2⟩ := small t
      rw [h2]
      intro c
      have := fair t' h1.le c
      simp only [snap, R, List.map_map, List.countP_map, Function.comp_def, hst _ _ h1.le]
      rw [countP_finRange, countP_finRange]
      exact this
    · rw [← shift_all (fun t => R.countP (fun b => b.2 t ≠ b.2 (t + 1)) ≤ 2) (fun t => by
        have : R.countP (fun b => b.2 (t + m) ≠ b.2 (t + m + 1)) =
            R.countP (fun b => b.2 t ≠ b.2 (t + 1)) := by
          refine List.countP_congr fun b hb => ?_
          rw [show t + m + 1 = t + 1 + (m : ℤ) by ring, (hsig b hb).anti hT, (hsig b hb).anti hT]
          simp
        rw [this])]
      obtain ⟨t', h1, h2⟩ := small t
      rw [h2]
      have e : ∀ x, s x ((t' : ℤ) + 1) = flipRow a b (t' + 1) x := fun x => by
        have := hst x (t' + 1) h1; push_cast at this; exact this
      simp only [R, List.countP_map, Function.comp_def, hst _ _ h1.le, e]
      rw [countP_finRange]
      refine (Finset.card_le_card (t := {a ⟨t', h1⟩, b ⟨t', h1⟩}) fun x hx => ?_).trans
        Finset.card_le_two
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases bead_cases bij x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · left
        have h3 := hx.2
        rw [flipRow_a bij, flipRow_a bij, ne_eq, decide_eq_decide] at h3
        exact congrArg a (Fin.ext (by dsimp only; omega))
      · right
        have h3 := hx.2
        rw [flipRow_b bij, flipRow_b bij, ne_eq, decide_eq_decide] at h3
        exact congrArg b (Fin.ext (by dsimp only; omega))
  let x₀ : Fin N.length := ⟨0, hn⟩
  let x₁ : Fin N.length := ⟨N.length - 1, by omega⟩
  obtain ⟨t, ht⟩ := g.costly m hT R hR hrun (s x₀) (s x₁) (hs _) (hs _)
  rw [← shift_all (fun t => (s x₀ t = s x₁ t ∧ k + A ≤ cost (s x₀ t) (row R t) (s x₁ t)) ∨
    (s x₀ t ≠ s x₁ t ∧ k + 1 + B ≤ cost (s x₀ t) (row R t) (s x₁ t))) (fun t => by
      rw [cost_shift hT hsig (hs _) (hs _), (hs x₀).anti hT, (hs x₁).anti hT]
      simp)] at ht
  obtain ⟨t', h1, h2⟩ := small t
  rw [h2] at ht
  have hrow : row R t' = List.ofFn (flipRow a b t') := by
    simp only [row, R, List.map_map, Function.comp_def, hst _ _ h1.le]
    exact (List.ofFn_eq_map).symm
  have hcost : cost (s x₀ t') (row R t') (s x₁ t') = cuts (flipRow a b t') := by
    rw [hrow, hst _ _ h1.le, hst _ _ h1.le]
    have gen : ∀ (n : ℕ) (hn : 0 < n) (r : Fin n → Bool),
        cost (r ⟨0, hn⟩) (List.ofFn r) (r ⟨n - 1, by omega⟩) = cuts r := by
      intro n hn r
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact cost_cuts n r
    exact gen _ hn _
  rw [hcost] at ht
  have h3 := hr t' h1.le
  rcases ht with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega

/-- Pairing beads of one colour: matched pairs of equal colours give fair rows. -/
theorem fair_of_pairs {α : Type*} [DecidableEq α] {N : List α} {m : ℕ} {a b : Fin m → Fin N.length}
    (bij : Function.Bijective (Sum.elim a b)) (col : ∀ i, N.get (a i) = N.get (b i)) (t : ℕ) :
    IsFair N (flipRow a b t) := by
  intro c
  let G := Equiv.ofBijective _ bij
  refine Finset.card_equiv ((G.symm.trans (Equiv.sumComm _ _)).trans G) fun x => ?_
  obtain ⟨y, rfl⟩ := G.surjective x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rcases y with i | i
  · change N.get (a i) = c ∧ flipRow a b t (a i) = true ↔
      N.get (b i) = c ∧ flipRow a b t (b i) = false
    rw [flipRow_a bij, flipRow_b bij, col i]; simp
  · change N.get (b i) = c ∧ flipRow a b t (b i) = true ↔
      N.get (a i) = c ∧ flipRow a b t (a i) = false
    rw [flipRow_a bij, flipRow_b bij, col i]; simp

/-- Every necklace has a flipping sequence of fair bisections. -/
theorem exists_flipping {α : Type*} [DecidableEq α] {N : List α} (h : IsNecklace N) :
    ∃ r, HasFlipping N r := by
  have hc : ∀ c, Fintype.card {x : Fin N.length // N.get x = c} = N.count c := fun c => by
    rw [Fintype.card_subtype, ← countP_finRange]
    conv_rhs => rw [← List.map_get_finRange N, List.count, List.countP_map]
    exact List.countP_congr fun x _ => by simp
  choose p hp using h
  let e : ∀ c, {x : Fin N.length // N.get x = c} ≃ Fin (p c) ⊕ Fin (p c) := fun c =>
    (Fintype.equivFinOfCardEq ((hc c).trans (hp c))).trans finSumFinEquiv.symm
  let E : Fin N.length ≃ (Σ c, Fin (p c)) ⊕ (Σ c, Fin (p c)) :=
    ((Equiv.sigmaFiberEquiv N.get).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaSumDistrib _ _)
  have fin : Finite (Σ c, Fin (p c)) := Finite.of_injective (fun s => E.symm (.inl s))
    fun x y h => Sum.inl.inj (E.symm.injective h)
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ c, Fin (p c))
  let a : Fin m → Fin N.length := fun i => E.symm (.inl (f.symm i))
  let b : Fin m → Fin N.length := fun i => E.symm (.inr (f.symm i))
  have ca : ∀ s, N.get (E.symm (.inl s)) = s.1 := fun s => ((e s.1).symm (.inl s.2)).2
  have cb : ∀ s, N.get (E.symm (.inr s)) = s.1 := fun s => ((e s.1).symm (.inr s.2)).2
  have bij : Function.Bijective (Sum.elim a b) := by
    have : Sum.elim a b = E.symm ∘ (Equiv.sumCongr f.symm f.symm) := by
      ext x; rcases x with x | x <;> rfl
    rw [this]
    exact E.symm.bijective.comp (Equiv.bijective _)
  refine ⟨N.length, m, a, b, ⟨bij, fun t _ => fair_of_pairs bij (fun i => ?_) t⟩, fun t _ => ?_⟩
  · rw [ca, cb]
  · exact (Finset.card_le_univ _).trans (by simp)

/-- `cut N` is attained and is a lower bound. -/
theorem cut_spec {α : Type*} [DecidableEq α] {N : List α} (h : IsNecklace N) :
    HasFlipping N (cut N) ∧ ∀ r, HasFlipping N r → cut N ≤ r :=
  ⟨Nat.sInf_mem (s := {r | HasFlipping N r}) (exists_flipping h), fun _ hr => Nat.sInf_le hr⟩

theorem family_cut (d o : ℕ) : numColours d + d + 2 ≤ cut (family d o) := by
  obtain ⟨z, hz⟩ := family_good d o
  have := lower_bound hz (cut_spec (family_necklace d o)).1
  omega

end NecklaceCuts
