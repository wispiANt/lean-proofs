module

public import FixedProof.Packets.OnePacket

@[expose] public section

/-!
# Observations of several rows

`see S z E`: the letters of the rows in `S`, read at `(0, z j)`, and the swap if it is at an edge of `E`.
-/

open Finset

namespace Packets

variable {r N : ℕ} [NeZero r]

lemma add_one_ne (hr : 2 ≤ r) (e : Fin r) : e + 1 ≠ e := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_add] at h1
  have h2 : ((1 : Fin r) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h2] at h1
  have h3 := e.2
  rcases Nat.lt_or_ge (e.1 + 1) r with h4 | h4
  · rw [Nat.mod_eq_of_lt h4] at h1; omega
  · rw [show e.1 + 1 = r by omega, Nat.mod_self] at h1; omega

/-- the observation -/
def see (S : Finset (Fin r)) (z : Fin r → ℤ) (E : Finset (Fin r)) (ω : Out r N) :
    (Fin r → Fin r) × Option (Fin r × Slot N) :=
  (fun j => if j ∈ S then rd j 0 (z j) ω else 0, match ω.2 with
    | none => none
    | some q => if q.1 ∈ E then some q else none)

/-- the conditions on an observation: inner edges are read at time `0`, the rows `i` and `l` are not seen -/
structure Obs (S : Finset (Fin r)) (z : Fin r → ℤ) (E : Finset (Fin r)) (i l : Fin r) : Prop where
  inner : ∀ e ∈ E, e ∈ S ∧ e + 1 ∈ S ∧ z e = 0
  outer : ∀ e ∈ S, e ∉ E → e + 1 ∉ S
  hi : i ∉ S
  hl : l ∉ S
  ne : i ≠ l

lemma Obs.adm {S : Finset (Fin r)} {z : Fin r → ℤ} {E : Finset (Fin r)} {i l : Fin r} (hr : 2 ≤ r) (h : Obs S z E i l)
    (f : (Fin r → Fin r) × Option (Fin r × Slot N) → ℂ) : Adm E i l fun ω : Out r N => f (see S z E ω) := by
  have ne : ∀ {j k : Fin r}, j ∈ S → k ∉ S → j ≠ k := fun h1 h2 h3 => h2 (h3 ▸ h1)
  have hsw : ∀ (π : Equiv.Perm (Fin r)) {j}, j ∈ S → (π * Equiv.swap i l) j = π j := fun π j hj => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne hj h.hi) (ne hj h.hl)]
  refine ⟨h.ne, fun e he => ?_, fun π q hq => ?_, fun π => ?_, fun π q hq => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.inner e he
    exact ⟨ne h1 h.hi, ne h2 h.hi, ne h1 h.hl, ne h2 h.hl⟩
  · refine ⟨if q.1 ∈ S ∧ Sees (z q.1) q.2 then π * Equiv.swap q.1 (q.1 + 1) else π, ?_⟩
    congr 1
    refine Prod.ext (funext fun j => ?_) (by simp [see, hq])
    simp only [see]
    by_cases hj : j ∈ S
    · simp only [hj, ite_true, rd_none, rd_some, not_sees_zero, and_false, ite_false]
      by_cases hc : q.1 ∈ S ∧ Sees (z q.1) q.2
      · rw [ite_eq_left hc]
        by_cases hjq : q.1 = j
        · subst hjq; simp [hc.2]
        · have : j ≠ q.1 + 1 := ne hj (h.outer _ hc.1 hq)
          simp only [hjq, false_and, ite_false]
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hjq) this]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨rfl, h2⟩; exact hc ⟨hj, h2⟩
    · simp [hj]
  · congr 1
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [see]
    by_cases hj : j ∈ S
    · simp only [hj, ite_true, rd_none, hsw π hj]
    · simp [hj]
  · congr 1
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [see]
    by_cases hj : j ∈ S
    · obtain ⟨-, -, h3⟩ := h.inner _ hq
      have : ¬ (q.1 = j ∧ Sees (z j) q.2) := by
        rintro ⟨rfl, h4⟩; rw [h3] at h4; exact not_sees_zero _ h4
      simp only [hj, ite_true, rd_some, this, not_sees_zero, and_false, ite_false, hsw π hj]
    · simp [hj]

/-- what an observation determines: letters of the rows in `S`, with inner edges read at any time -/
lemma see_rd {S : Finset (Fin r)} {z : Fin r → ℤ} {E : Finset (Fin r)} {i l : Fin r} (ho : Obs S z E i l) {ω ω' : Out r N}
    (h : see S z E ω = see S z E ω') {j : Fin r} (hj : j ∈ S) {x y : ℤ} (hx : j - 1 ∈ E ∨ x = 0) (hy : j ∈ E ∨ y = z j) :
    rd j x y ω = rd j x y ω' := by
  obtain ⟨π, o⟩ := ω
  obtain ⟨π', o'⟩ := ω'
  have h1 := fun j => congrFun (congrArg Prod.fst h) j
  have h2 := congrArg Prod.snd h
  simp only [see] at h1 h2
  -- the letter of a row in `S` if the swap is at an inner edge or absent
  have key : ∀ (π : Equiv.Perm (Fin r)) (q : Fin r × Slot N), q.1 ∉ E → ∀ {k}, k ∈ S → ∀ {x y : ℤ}, (k - 1 ∈ E ∨ x = 0) →
      (k ∈ E ∨ y = z k) → rd k x y (π, some q) = rd k 0 (z k) (π, some q) := by
    intro π q hq k _ x y hx hy
    rw [rd_some, rd_some]
    have e1 : (q.1 = k ∧ Sees y q.2) ↔ (q.1 = k ∧ Sees (z k) q.2) := by
      constructor <;> rintro ⟨rfl, h3⟩ <;> rcases hy with hy | rfl <;> first | exact absurd hy hq | exact ⟨rfl, h3⟩
    have e2 : ¬(q.1 + 1 = k ∧ Sees x q.2) := by
      rintro ⟨rfl, h3⟩
      rcases hx with hx | rfl
      · rw [add_sub_cancel_right] at hx; exact hq hx
      · exact not_sees_zero _ h3
    simp only [e1, e2, not_sees_zero, and_false]
  have key2 : ∀ (π : Equiv.Perm (Fin r)) (q : Fin r × Slot N), q.1 ∈ E → ∀ k, rd k 0 (z k) (π, some q) = π k := by
    intro π q hq k
    rw [rd_some]
    have : ¬(q.1 = k ∧ Sees (z k) q.2) := by
      rintro ⟨rfl, h4⟩; rw [(ho.inner _ hq).2.2] at h4; exact not_sees_zero _ h4
    simp only [this, not_sees_zero, and_false, ite_false]
  have key3 : ∀ (π : Equiv.Perm (Fin r)) (o : Option (Fin r × Slot N)), (∀ q, o = some q → q.1 ∉ E) →
      rd j x y (π, o) = rd j 0 (z j) (π, o) := by
    rintro π (_ | q) ho
    · rfl
    · exact key π q (ho q rfl) hj hx hy
  by_cases hE : ∃ q, o = some q ∧ q.1 ∈ E
  · obtain ⟨q, rfl, hq⟩ := hE
    have hq' : o' = some q := by
      rcases o' with _ | q'
      · simp [hq] at h2
      · by_cases h3 : q'.1 ∈ E
        · simp only [hq, h3, ite_true] at h2; exact h2.symm
        · simp [hq, h3] at h2
    subst hq'
    have e : ∀ k ∈ S, π k = π' k := fun k hk => by
      have := h1 k
      simpa only [hk, ite_true, key2 _ q hq] using this
    obtain ⟨m1, m2, -⟩ := ho.inner _ hq
    rw [rd_some, rd_some]
    by_cases c1 : q.1 = j ∧ Sees y q.2
    · rw [ite_eq_left c1, ite_eq_left c1, ← c1.1]; exact e _ m2
    · rw [ite_eq_right c1, ite_eq_right c1]
      split_ifs
      · exact e _ m1
      · exact e _ hj
  · push Not at hE
    have hE' : ∀ q, o' = some q → q.1 ∉ E := by
      rintro q rfl hq
      rcases o with _ | q'
      · simp [hq] at h2
      · simp [hq, hE q' rfl] at h2
    rw [key3 π o hE, key3 π' o' hE']
    have := h1 j
    simpa only [hj, ite_true] using this

end Packets
