module

public import FMS1.Cycbp.ChordK
import all FMS1.Cycbp.ChordK

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/OrderK.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# Graphs on exactly k vertices (stage 4): τ_k(G) ≤ (k+1)/2

Paper: `sec_orderk.tex`, Proposition "orderk" (upper bound). If the ends of every Hamiltonian path
are adjacent, `G` is stable. Otherwise `G_1` contains a Hamiltonian cycle `C`; if every edge of `G_1`
is an edge of `C`, `G_1` is stable (`cycle_path_ends`); otherwise `G_1` has a chord of `C`, cutting
off `j ≤ h` edges, so it contains a rotated copy of `J(k,j)`, and `G_{1+h}` is complete by (Mono) and
the chord theorem.

The proposition does not need connectivity (on `k` vertices, no Hamiltonian path means stable). It is
stated for any finite vertex type with exactly `k` elements.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

/-! ## Arithmetic of `cv` -/

theorem cv_self (hk : 0 < k) (u : Fin k) : cv hk (u.val : ℤ) = u := by
  apply Fin.ext
  have := cv_of_lt hk (x := (u.val : ℤ)) (by omega) (by omega)
  exact_mod_cast this

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

theorem dvd_of_emod_one (hk2 : 2 ≤ k) {a : ℤ} (h : a % k = 1) : (k : ℤ) ∣ a - 1 := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (1 : ℤ) % k = 1 from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

theorem dvd_of_emod_eq (_hk : 0 < k) {a : ℤ} {c : ℕ} (hc : c < k) (h : a % k = c) :
    (k : ℤ) ∣ a - c := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (c : ℤ) % k = c from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

/-- Adjacency in `J(k,j)` by representatives. -/
theorem Jg_adj_cv (hk2 : 2 ≤ k) {j : ℕ} {x y : ℤ}
    (h : (Jg k j).Adj (cv (by omega) x) (cv (by omega) y)) :
    (y - x) % k = 1 ∨ (x - y) % k = 1 ∨ (x % k = 0 ∧ y % k = j) ∨ (x % k = j ∧ y % k = 0) := by
  have hk : 0 < k := by omega
  obtain ⟨-, h⟩ := h
  have ex := cv_val hk x
  have ey := cv_val hk y
  rw [ex, ey, ← Int.sub_emod, ← Int.sub_emod] at h
  rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> omega

/-- In the cycle `J(k,1) = C_k`, the neighbours of `c_s` are `c_{s-1}` and `c_{s+1}`. -/
theorem cyc_nbrs (hk2 : 2 ≤ k) (s : ℤ) (w : Fin k) (h : (Jg k 1).Adj (cv (by omega) s) w) :
    w = cv (by omega) (s - 1) ∨ w = cv (by omega) (s + 1) := by
  have hk : 0 < k := by omega
  rw [← cv_self hk w] at h ⊢
  rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; apply cv_eq_of_dvd hk
    have := dvd_of_emod_one hk2 h
    rwa [show (w.val : ℤ) - (s + 1) = (w.val : ℤ) - s - 1 by ring]
  · left; apply cv_eq_of_dvd hk
    obtain ⟨m, hm⟩ := dvd_of_emod_one hk2 h
    exact ⟨-m, by linarith⟩
  · right; apply cv_eq_of_dvd hk
    have d1 := Int.dvd_of_emod_eq_zero h1
    have d2 := dvd_of_emod_eq hk (c := 1) (by omega) h2
    obtain ⟨m1, hm1⟩ := d1
    obtain ⟨m2, hm2⟩ := d2
    exact ⟨m2 - m1, by push_cast at hm2; linarith⟩
  · left; apply cv_eq_of_dvd hk
    have d1 := dvd_of_emod_eq hk (c := 1) (by omega) h1
    have d2 := Int.dvd_of_emod_eq_zero h2
    obtain ⟨m1, hm1⟩ := d1
    obtain ⟨m2, hm2⟩ := d2
    exact ⟨m2 - m1, by push_cast at hm1; linarith⟩

theorem cv_ne_two (hk3 : 3 ≤ k) (S : ℤ) : cv (k := k) (by omega) (S + 1) ≠ cv (by omega) (S - 1) := by
  intro h
  have := (cv_eq_iff (by omega)).mp h
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)
  rw [show S + 1 - (S - 1) = 2 by ring] at hd
  have := Int.le_of_dvd (by norm_num) hd
  omega

/-! ## The cycle is stable -/

/-- **A Hamiltonian path of `C_k` has adjacent ends** (`k ≥ 3`): it runs around the cycle. -/
theorem cycle_path_ends (hk3 : 3 ≤ k) {f : ℕ → Fin k} {a b : Fin k}
    (hf : IsPathFn (Jg k 1) k f a b) : (Jg k 1).Adj a b := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  set s0 : ℤ := ((f 0).val : ℤ) with hs0
  have f0 : f 0 = cv hk s0 := (cv_self hk (f 0)).symm
  have a1 := hf.adj 0 (by omega)
  rw [f0] at a1
  -- the direction `d = ±1`, and `f t = c_{s0 + d t}`
  have run : ∀ d : ℤ, (d = 1 ∨ d = -1) → f 1 = cv hk (s0 + d) →
      ∀ t, t + 1 < k → f t = cv hk (s0 + d * t) ∧ f (t + 1) = cv hk (s0 + d * (t + 1)) := by
    intro d hd h1 t
    induction t with
    | zero => intro _; simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]; exact ⟨f0, h1⟩
    | succ t ih =>
      intro ht
      obtain ⟨e0, e1⟩ := ih (by omega)
      refine ⟨by rw [e1]; push_cast; ring_nf, ?_⟩
      have hN : ∀ w, (Jg k 1).Adj (f (t + 1)) w →
          w = cv hk (s0 + d * (t + 1) - 1) ∨ w = cv hk (s0 + d * (t + 1) + 1) := by
        intro w hw; rw [e1] at hw; exact cyc_nbrs hk2 _ w hw
      rcases hf.interior (i := t + 1) (by omega) (by omega) hN with ⟨g0, g2⟩ | ⟨g0, g2⟩ <;>
        rw [show t + 1 - 1 = t by omega] at g0 <;> rw [e0] at g0 <;> rcases hd with rfl | rfl
      · rw [g2]; push_cast; ring_nf
      · exfalso
        apply cv_ne_two hk3 (s0 + -1 * ((t : ℤ) + 1))
        rw [← g0]; congr 1; ring
      · exfalso
        apply cv_ne_two hk3 (s0 + 1 * ((t : ℤ) + 1))
        rw [← g0]; congr 1; ring
      · rw [g2]; push_cast; ring_nf
  have hb : f (k - 1) = b := hf.stop
  have ha : f 0 = a := hf.start
  rcases cyc_nbrs hk2 s0 (f 1) a1 with h1 | h1
  · -- d = -1: f (k-1) = c_{s0 - (k-1)} = c_{s0 + 1}
    have := (run (-1) (Or.inr rfl) (by rw [h1]; ring_nf) (k - 2) (by omega)).2
    rw [show k - 2 + 1 = k - 1 by omega, hb] at this
    rw [← ha, this, f0, cv_eq_of_dvd hk (a := s0 + -1 * (((k - 2 : ℕ) : ℤ) + 1)) (b := s0 + 1)
      ⟨-1, by push_cast [show 2 ≤ k by omega]; ring⟩]
    exact Jg_cyc hk2 1 s0
  · have := (run 1 (Or.inl rfl) (by rw [h1]) (k - 2) (by omega)).2
    rw [show k - 2 + 1 = k - 1 by omega, hb] at this
    rw [← ha, this, f0, cv_eq_of_dvd hk (a := s0 + 1 * (((k - 2 : ℕ) : ℤ) + 1)) (b := s0 - 1)
      ⟨1, by push_cast [show 2 ≤ k by omega]; ring⟩]
    have := Jg_cyc hk2 1 (s0 - 1)
    rw [sub_add_cancel] at this
    exact this.symm

/-! ## Proposition orderk -/

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

theorem map_top_of_surj {V : Type u} {W : Type*} (φ : V ↪ W) (hφ : Function.Surjective φ) :
    (⊤ : SimpleGraph V).map φ = ⊤ := by
  ext a b
  rw [SimpleGraph.map_adj]
  simp only [top_adj]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact φ.injective.ne h
  · intro hab
    obtain ⟨a', rfl⟩ := hφ a
    obtain ⟨b', rfl⟩ := hφ b
    exact ⟨a', b', fun e => hab (by rw [e]), rfl, rfl⟩

/-- **Proposition (order k).** For odd `k ≥ 5` and any graph `G` on exactly `k` vertices,
`τ_k(G) ≤ (k+1)/2`. -/
theorem orderk_le {V : Type u} [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ (k + 1) / 2 := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  by_cases hst : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨hne, hp⟩)
        · exact h
        · exact hst x y hne hp
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  push Not at hst
  obtain ⟨x, y, hne, hp, hnadj⟩ := hst
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  -- the Hamiltonian path as a bijection `E : Fin k → V`
  let E : Fin k → V := fun t => f t.val
  have hEi : Function.Injective E := fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e)
  have hEb : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hEi, by simp [hV]⟩
  set G1 := proc k G 1 with hG1
  have hG1s : G1 = step k G := by rw [hG1, proc_succ, proc_zero]
  -- the Hamiltonian cycle E(0) E(1) ⋯ E(k-1) E(0) in G_1
  have hstep : ∀ p q : Fin k, ((q.val : ℤ) - p.val) % k = 1 → G1.Adj (E p) (E q) := by
    intro p q h
    have hpl := p.isLt
    have hql := q.isLt
    rw [hG1s]
    by_cases hpq : p.val < q.val
    · have e := emod_inj hk (lo := 0) (x := (q.val : ℤ) - p.val) (y := 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [h, Int.emod_eq_of_lt (by omega) (by omega)])
      apply le_step
      have := hf.adj p.val (by omega)
      simp only [E]
      rwa [show q.val = p.val + 1 by omega]
    · have e := emod_inj hk (lo := -(k : ℤ) + 1) (x := (q.val : ℤ) - p.val) (y := 1 - k) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [h, show (1 : ℤ) - k = 1 + k * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)])
      have hp' : p.val = k - 1 := by omega
      have hq' : q.val = 0 := by omega
      simp only [E, hp', hq']
      rw [hf.start, hf.stop]
      exact Or.inr ⟨hne.symm, hp.symm⟩
  have hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q) := by
    intro p q h
    rw [← cv_self hk p, ← cv_self hk q] at h
    rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hstep p q h
    · exact (hstep q p h).symm
    · apply hstep p q
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (q.val : ℤ) - p.val = 1 by push_cast at h2; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · apply (hstep q p _).symm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (p.val : ℤ) - q.val = 1 by push_cast at h1; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hch : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ ¬ (Jg k 1).Adj p q
  · -- a chord of the cycle: a rotated J(k,j) inside G_1
    obtain ⟨p, q, hpq, hnc⟩ := hch
    have hp := p.isLt
    have hq := q.isLt
    have hne' : p ≠ q := fun e => G1.ne_of_adj hpq (by rw [e])
    have hpv : p.val ≠ q.val := fun e => hne' (Fin.ext e)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (q.val + k - p.val) % k := ⟨_, rfl⟩
    have hdk : d < k := hd ▸ Nat.mod_lt _ hk
    have hdq : (k : ℤ) ∣ (q.val : ℤ) - (p.val + d) := by
      obtain ⟨m, hm⟩ : ∃ m, m = (q.val + k - p.val) / k := ⟨_, rfl⟩
      have h1 := Nat.mod_add_div (q.val + k - p.val) k
      rw [← hd, ← hm] at h1
      have h2 : ((d + k * m : ℕ) : ℤ) = ((q.val + k - p.val : ℕ) : ℤ) := by rw [h1]
      push_cast [show p.val ≤ q.val + k by omega] at h2
      exact ⟨(m : ℤ) - 1, by linarith⟩
    -- the cyclic distance d is not 0, 1, k-1
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at hdq
      apply hpv
      have := cv_eq_of_dvd hk hdq
      rw [Nat.cast_zero, add_zero, cv_self, cv_self] at this
      exact congrArg Fin.val this.symm
    have hd1 : d ≠ 1 ∧ d ≠ k - 1 := by
      constructor
      · intro h1; apply hnc
        have e : cv hk (q.val : ℤ) = cv hk ((p.val : ℤ) + 1) := by
          rw [h1] at hdq; exact cv_eq_of_dvd hk (by push_cast at hdq; exact hdq)
        rw [cv_self] at e
        rw [e]
        have := Jg_cyc hk2 1 (p.val : ℤ)
        rwa [cv_self] at this
      · intro h1; apply hnc
        have e : cv hk (p.val : ℤ) = cv hk ((q.val : ℤ) + 1) := by
          rw [h1] at hdq
          apply cv_eq_of_dvd hk
          obtain ⟨m, hm⟩ := hdq
          exact ⟨-m - 1, by push_cast [show 1 ≤ k by omega] at hm ⊢; linarith⟩
        rw [cv_self] at e
        rw [e]
        have := (Jg_cyc hk2 1 (q.val : ℤ)).symm
        rwa [cv_self] at this
    -- choose the shorter arc: start s, chord length j ≤ h, other end t ≡ s + j
    obtain ⟨s, t, j, hj2, hjh, hst, hadj⟩ : ∃ s t : Fin k, ∃ j : ℕ, 2 ≤ j ∧ j ≤ (k - 1) / 2 ∧
        (k : ℤ) ∣ (t.val : ℤ) - (s.val + j) ∧ G1.Adj (E s) (E t) := by
      by_cases hdh : d ≤ (k - 1) / 2
      · exact ⟨p, q, d, by omega, hdh, hdq, hpq⟩
      · refine ⟨q, p, k - d, by omega, by omega, ?_, hpq.symm⟩
        obtain ⟨m, hm⟩ := hdq
        exact ⟨-m - 1, by push_cast [show d ≤ k by omega]; linarith⟩
    -- the rotation φ(c_x) = E(c_{s+x})
    let φf : Fin k → V := fun z => E (cv hk ((s.val : ℤ) + z.val))
    have hφi : Function.Injective φf := by
      intro z w e
      have e' := hEi e
      have := cv_inj hk (lo := (s.val : ℤ)) (by omega) (by omega) (by omega) (by omega) e'
      exact Fin.ext (by omega)
    let φ : Fin k ↪ V := ⟨φf, hφi⟩
    have hφs : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φf).mpr ⟨hφi, by simp [hV]⟩).2
    have hJ : (Jg k j).map φ ≤ G1 := by
      intro a b hab
      rw [SimpleGraph.map_adj] at hab
      obtain ⟨z, w, hzw, rfl, rfl⟩ := hab
      have hz := z.isLt
      have hw := w.isLt
      rw [← cv_self hk z, ← cv_self hk w] at hzw
      change G1.Adj (E (cv hk ((s.val : ℤ) + z.val))) (E (cv hk ((s.val : ℤ) + w.val)))
      rcases Jg_adj_cv hk2 hzw with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e : cv hk ((s.val : ℤ) + w.val) = cv hk ((s.val : ℤ) + z.val + 1) := by
          apply cv_eq_of_dvd hk
          have := dvd_of_emod_one hk2 h
          rwa [show (s.val : ℤ) + w.val - ((s.val : ℤ) + z.val + 1) = (w.val : ℤ) - z.val - 1 by ring]
        rw [e]; exact hcyc _ _ (Jg_cyc hk2 1 _)
      · have e : cv hk ((s.val : ℤ) + z.val) = cv hk ((s.val : ℤ) + w.val + 1) := by
          apply cv_eq_of_dvd hk
          have := dvd_of_emod_one hk2 h
          rwa [show (s.val : ℤ) + z.val - ((s.val : ℤ) + w.val + 1) = (z.val : ℤ) - w.val - 1 by ring]
        rw [e]; exact (hcyc _ _ (Jg_cyc hk2 1 _)).symm
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        have ez : cv hk ((s.val : ℤ) + z.val) = s := by rw [h1, add_zero, cv_self]
        have ew : cv hk ((s.val : ℤ) + w.val) = t := by
          rw [h2, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
        rw [ez, ew]; exact hadj
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        have ez : cv hk ((s.val : ℤ) + w.val) = s := by rw [h2, add_zero, cv_self]
        have ew : cv hk ((s.val : ℤ) + z.val) = t := by
          rw [h1, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
        rw [ez, ew]; exact hadj.symm
    have htop : proc k G ((k - 1) / 2 + 1) = ⊤ := by
      apply top_le_iff.mp
      have h1 := proc_le_proc (k := k) hJ ((k - 1) / 2)
      rw [proc_map, show proc k (Jg k j) ((k - 1) / 2) = ⊤ from chord_le_h hk5 hko hj2 hjh,
        map_top_of_surj φ hφs, hG1, proc_proc] at h1
      exact h1
    have := runTime_le_of_top htop
    omega
  · -- G_1 is the cycle: stable
    push Not at hch
    let Eq := Equiv.ofBijective E hEb
    have hs : step k G1 = G1 := by
      ext a b
      constructor
      · rintro (h | ⟨hab, hp⟩)
        · exact h
        obtain ⟨g, hg⟩ := hp.exists_isPathFn
        have hg' : IsPathFn (Jg k 1) k (fun t => Eq.symm (g t)) (Eq.symm a) (Eq.symm b) :=
          { pos := hg.pos
            start := by rw [hg.start]
            stop := by rw [hg.stop]
            adj := fun t ht => hch _ _ (by
              change G1.Adj (Eq (Eq.symm (g t))) (Eq (Eq.symm (g (t + 1))))
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg.adj t ht)
            inj := fun t₁ t₂ h₁ h₂ e => hg.inj t₁ t₂ h₁ h₂ (Eq.symm.injective e) }
        have := hcyc _ _ (cycle_path_ends (by omega) hg')
        change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b)) at this
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      · exact Or.inl
    have : runTime k G ≤ 1 := runTime_le (by rw [proc_succ k G 1, ← hG1, hs])
    omega

end Cycbp
