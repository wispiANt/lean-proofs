module

public import Plagne.Torsion
public import Plagne.Fibre

@[expose] public section


/-! # The upper bound `ρ ≤ u`: sets with small doubling (Eliahou, Kervaire and Plagne)

In every finite abelian group `Q` and for every `1 ≤ c ≤ |Q|` there is a `c`-set `B` with
`|B + B| ≤ 2c - 1` (lexicographic initial segments along a cyclic subgroup and the quotient).
Lifting such a set from `G ⧸ H` with `|H| = d` gives an `m`-set with `|A + A| ≤ cost m d`.
-/

open Finset
open scoped Pointwise Classical

namespace Plagne

universe w

variable {G : Type*} [AddCommGroup G]

/-- Preimage of a set of cosets. -/
noncomputable def lift [Fintype G] (H : AddSubgroup G) (X : Finset (G ⧸ H)) : Finset G :=
  univ.filter fun g => QuotientAddGroup.mk' H g ∈ X

lemma mem_lift [Fintype G] {H : AddSubgroup G} {X : Finset (G ⧸ H)} {g : G} :
    g ∈ lift H X ↔ QuotientAddGroup.mk' H g ∈ X := by
  rw [lift, mem_filter]; simp

lemma card_lift [Fintype G] (H : AddSubgroup G) (X : Finset (G ⧸ H)) :
    #(lift H X) = #X * Nat.card H := by
  set Kf : Finset G := univ.filter (· ∈ H)
  have hK : ∀ g, g ∈ Kf ↔ g ∈ H := by simp [Kf]
  rw [card_eq_sum_card_fiberwise (s := lift H X) (f := QuotientAddGroup.mk' H) (t := X)
    (fun g hg => mem_lift.mp hg), sum_const_nat (m := Nat.card H)]
  intro γ hγ
  obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk'_surjective H γ
  have : (lift H X).filter (fun g => QuotientAddGroup.mk' H g = QuotientAddGroup.mk' H g₀) =
      Kf.image (g₀ + ·) := by
    ext w
    rw [mem_coset hK g₀ w, mem_filter, mem_lift]
    constructor
    · exact fun h => h.2
    · intro e; exact ⟨e ▸ hγ, e⟩
  rw [this, card_coset, natCard_eq_card hK]

lemma lift_add [Fintype G] (H : AddSubgroup G) (X Y : Finset (G ⧸ H)) :
    lift H X + lift H Y ⊆ lift H (X + Y) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  rw [mem_lift, map_add]
  exact add_mem_add (mem_lift.mp ha) (mem_lift.mp hb)

/-- A progression `w, w + g, …, w + (s-1) g`. -/
noncomputable def prog (w g : G) (s : ℕ) : Finset G := (range s).image fun i => w + i • g

lemma card_prog_le (w g : G) (s : ℕ) : #(prog w g s) ≤ s :=
  card_image_le.trans (card_range s).le

lemma card_prog [Finite G] (w g : G) {s : ℕ} (hs : s ≤ addOrderOf g) : #(prog w g s) = s := by
  rw [prog, card_image_of_injOn, card_range]
  intro i hi j hj e
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact nsmul_injOn_Iio_addOrderOf (by simpa using (by omega : i < addOrderOf g))
    (by simpa using (by omega : j < addOrderOf g)) (add_left_cancel e)

lemma prog_add (w w' g : G) (s s' : ℕ) (hs : 1 ≤ s) (hs' : 1 ≤ s') :
    prog w g s + prog w' g s' ⊆ prog (w + w') g (s + s' - 1) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  simp only [mem_range] at hi hj
  exact mem_image.mpr ⟨i + j, mem_range.mpr (by omega), by rw [add_nsmul]; abel⟩

lemma mem_prog_mk [Fintype G] {H : AddSubgroup G} {w g : G} (hg : g ∈ H) {s : ℕ} {z : G}
    (hz : z ∈ prog w g s) : QuotientAddGroup.mk' H z = QuotientAddGroup.mk' H w := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hz
  have h0 : QuotientAddGroup.mk' H g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr hg
  rw [map_add, map_nsmul, h0, nsmul_zero, add_zero]

theorem small_doubling : ∀ (n : ℕ) (Q : Type w) [AddCommGroup Q] [Finite Q], Nat.card Q = n →
    ∀ c, 1 ≤ c → c ≤ n → ∃ B : Finset Q, #B = c ∧ #(B + B) ≤ 2 * c - 1 ∧
      (c < n → ∃ x ∉ B, #(B + insert x B) ≤ 2 * c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q _ _ hn c hc hcn
  have := Fintype.ofFinite Q
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  swap
  · refine ⟨{0}, by simp; omega, by simp; omega, fun h => by omega⟩
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hn ▸ hn1)
  obtain ⟨g, hg⟩ := exists_ne (0 : Q)
  set e := addOrderOf g with he
  have epos : 0 < e := addOrderOf_pos g
  have e2 : 2 ≤ e := by
    have : e ≠ 1 := fun h => hg (AddMonoid.addOrderOf_eq_one_iff.mp h)
    omega
  set C := AddSubgroup.zmultiples g
  have hgC : g ∈ C := AddSubgroup.mem_zmultiples g
  have cC : Nat.card C = e := Nat.card_zmultiples g
  set π := QuotientAddGroup.mk' C
  set n' := Nat.card (Q ⧸ C)
  have hQ : n = n' * e := by rw [← hn, ← cC]; exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
  have n'pos : 0 < n' := Nat.card_pos
  have hlt : n' < n := by rw [hQ]; nlinarith
  set q := c / e
  set r := c % e
  have hcqr : c = q * e + r := by rw [Nat.div_add_mod' c e]
  have hre : r < e := Nat.mod_lt c epos
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · -- a single progression
    have hce : c < e := by rw [hcqr, hq0]; simpa using hre
    refine ⟨prog 0 g c, card_prog 0 g hce.le, ?_, fun _ => ⟨0 + c • g, ?_, ?_⟩⟩
    · exact (card_le_card (prog_add 0 0 g c c hc hc)).trans
        ((card_prog_le (0 + 0) g (c + c - 1)).trans (by omega))
    · intro hmem
      obtain ⟨i, hi, e'⟩ := mem_image.mp hmem
      simp only [mem_range] at hi
      have := nsmul_injOn_Iio_addOrderOf (x := g) (by simpa using (by omega : i < e))
        (by simpa using hce) (add_left_cancel e')
      omega
    · have : insert (0 + c • g) (prog 0 g c) = prog 0 g (c + 1) := by
        rw [prog, prog, range_add_one, image_insert]
      rw [this]
      exact (card_le_card (prog_add 0 0 g c (c + 1) hc (by omega))).trans
        ((card_prog_le (0 + 0) g (c + (c + 1) - 1)).trans (by omega))
  -- lift from the quotient
  have hqn : q ≤ n' := by
    by_contra h
    have : (n' + 1) * e ≤ q * e := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this
    omega
  obtain ⟨B', hB'c, hB'2₀, hB'x₀⟩ := ih n' hlt (Q ⧸ C) rfl q hqpos hqn
  have hB'2 : #(B' + B') ≤ 2 * q - 1 := by convert hB'2₀
  have hB'x : q < n' → ∃ x ∉ B', #(B' + insert x B') ≤ 2 * q := by
    intro h
    obtain ⟨x, hx, hb⟩ := hB'x₀ h
    exact ⟨x, hx, by convert hb⟩
  have cL : #(lift C B') = q * e := by rw [card_lift, cC, hB'c]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · refine ⟨lift C B', by rw [cL, hcqr, hr0, add_zero], ?_, fun hcn' => ?_⟩
    · calc #(lift C B' + lift C B') ≤ #(lift C (B' + B')) := card_le_card (lift_add C B' B')
        _ = #(B' + B') * e := by rw [card_lift, cC]
        _ ≤ (2 * q - 1) * e := Nat.mul_le_mul_right _ hB'2
        _ ≤ 2 * c - 1 := by
          rw [hcqr, hr0, add_zero, Nat.sub_mul, one_mul, mul_assoc]
          omega
    · have hqn' : q < n' := by
        by_contra h
        have : q = n' := by omega
        rw [hcqr, hr0, add_zero, this, ← hQ] at hcn'
        omega
      obtain ⟨x', hx', hx'b⟩ := hB'x hqn'
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective C x'
      refine ⟨y, fun h => hx' (mem_lift.mp h), ?_⟩
      have : insert y (lift C B') ⊆ lift C (insert (π y) B') := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_lift.mpr (mem_insert_self _ _)
        · exact mem_lift.mpr (mem_insert_of_mem (mem_lift.mp hz))
      calc #(lift C B' + insert y (lift C B')) ≤ #(lift C (B' + insert (π y) B')) :=
            card_le_card ((add_subset_add_left this).trans (lift_add C _ _))
        _ = #(B' + insert (π y) B') * e := by rw [card_lift, cC]
        _ ≤ (2 * q) * e := Nat.mul_le_mul_right _ hx'b
        _ = 2 * c := by rw [hcqr, hr0, add_zero, mul_assoc]
  · -- a partial coset on top
    have hqn' : q < n' := by
      by_contra h
      have : q = n' := by omega
      rw [this, ← hQ] at hcqr
      omega
    obtain ⟨x', hx', hx'b⟩ := hB'x hqn'
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective C x'
    set Y := prog y g r
    have Yπ : ∀ z ∈ Y, π z = π y := fun z hz => mem_prog_mk hgC hz
    have disj : Disjoint (lift C B') Y := by
      rw [disjoint_left]
      intro z hz hz'
      exact hx' (Yπ z hz' ▸ mem_lift.mp hz)
    set W := B' + insert (π y) B'
    set L := lift C B'
    have L1 : L + L ⊆ lift C W := (lift_add C B' B').trans (by
      intro z hz; exact mem_lift.mpr (add_subset_add_left (subset_insert _ _) (mem_lift.mp hz)))
    have L2 : ∀ s, L + prog y g s ⊆ lift C W := by
      intro s z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [mem_lift, map_add, mem_prog_mk hgC hb]
      exact add_mem_add (mem_lift.mp ha) (mem_insert_self _ _)
    have key : ∀ s s', 1 ≤ s → 1 ≤ s' →
        (L ∪ prog y g s) + (L ∪ prog y g s') ⊆ lift C W ∪ prog (y + y) g (s + s' - 1) := by
      intro s s' hs hs'
      rw [union_add, add_union, add_union]
      apply union_subset (union_subset (L1.trans subset_union_left) ((L2 s').trans subset_union_left))
      apply union_subset
      · rw [add_comm]; exact (L2 s).trans subset_union_left
      · exact (prog_add y y g s s' hs hs').trans subset_union_right
    have cW : #(lift C W) ≤ 2 * q * e := by
      rw [card_lift, cC]; exact Nat.mul_le_mul_right _ hx'b
    have ec : 2 * c = 2 * q * e + 2 * r := by rw [hcqr]; ring
    refine ⟨L ∪ Y, ?_, ?_, fun _ => ⟨y + r • g, ?_, ?_⟩⟩
    · rw [card_union_of_disjoint disj, cL, card_prog y g hre.le, hcqr]
    · calc #((L ∪ Y) + (L ∪ Y)) ≤ #(lift C W ∪ prog (y + y) g (r + r - 1)) :=
            card_le_card (key r r hrpos hrpos)
        _ ≤ #(lift C W) + (r + r - 1) := (card_union_le _ _).trans (by
            have := card_prog_le (y + y) g (r + r - 1); omega)
        _ ≤ 2 * c - 1 := by omega
    · intro hmem
      rcases mem_union.mp hmem with h | h
      · have : π (y + r • g) = π y := mem_prog_mk hgC (s := r + 1)
          (mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩)
        exact hx' (this ▸ mem_lift.mp h)
      · obtain ⟨i, hi, e'⟩ := mem_image.mp h
        simp only [mem_range] at hi
        have := nsmul_injOn_Iio_addOrderOf (x := g) (by simpa using (by omega : i < e))
          (by simpa using hre) (add_left_cancel e')
        omega
    · have : insert (y + r • g) (L ∪ Y) = L ∪ prog y g (r + 1) := by
        rw [← union_insert, prog, range_add_one, image_insert]; rfl
      rw [this]
      calc #((L ∪ Y) + (L ∪ prog y g (r + 1))) ≤ #(lift C W ∪ prog (y + y) g (r + (r + 1) - 1)) :=
            card_le_card (key r (r + 1) hrpos (by omega))
        _ ≤ #(lift C W) + (r + (r + 1) - 1) := (card_union_le _ _).trans (by
            have := card_prog_le (y + y) g (r + (r + 1) - 1); omega)
        _ ≤ 2 * c := by omega


/-- `ρ(G, m) ≤ u(|G|, m)`: an `m`-set with `|A + A| ≤ u(|G|, m)`. -/
theorem upper (G : Type w) [AddCommGroup G] [Finite G] {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m ≤ Nat.card G) : ∃ A : Finset G, #A = m ∧ #(A + A) ≤ u (Nat.card G) m := by
  have := Fintype.ofFinite G
  obtain ⟨d, hd, hdn, e⟩ := u_spec (Nat.card_pos (α := G)) m
  obtain ⟨H, hH⟩ := exists_card_eq _ G rfl d hdn
  have hQ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [hH] at hQ
  set c := (m - 1) / d + 1
  have hcQ : c ≤ Nat.card (G ⧸ H) := by
    have : (m - 1) / d < Nat.card (G ⧸ H) := by
      apply Nat.div_lt_of_lt_mul
      have : Nat.card G = d * Nat.card (G ⧸ H) := by rw [hQ, mul_comm]
      omega
    exact Nat.succ_le_of_lt this
  obtain ⟨B, hBc, hB2₀, -⟩ := small_doubling _ (G ⧸ H) rfl c (Nat.le_add_left 1 _) hcQ
  have hB2 : #(B + B) ≤ 2 * c - 1 := by convert hB2₀
  have cL : #(lift H B) = c * d := by rw [card_lift, hBc, hH]
  obtain ⟨A, hAL, hAm⟩ := exists_subset_card_eq (s := lift H B) (n := m)
    (by rw [cL]; exact ceil_mul_ge m d hd)
  refine ⟨A, hAm, ?_⟩
  calc #(A + A) ≤ #(lift H (B + B)) :=
        card_le_card ((add_subset_add hAL hAL).trans (lift_add H B B))
    _ = #(B + B) * d := by rw [card_lift, hH]
    _ ≤ (2 * c - 1) * d := Nat.mul_le_mul_right _ hB2
    _ = u (Nat.card G) m := by rw [e, cost]; congr 1

end Plagne
