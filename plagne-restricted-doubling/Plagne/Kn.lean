module

public import Plagne.Basic

@[expose] public section


/-! # Numeric facts about u and consequences of Kneser's theorem -/

open Finset
open scoped Pointwise Classical

namespace Plagne

/-- If m ≤ 2w, then u(2N, m) ≤ 2 u(N, w). -/
lemma u_two_mul {N m w : ℕ} (hN : 0 < N) (hw : 1 ≤ w) (hm : m ≤ 2 * w) :
    u (2 * N) m ≤ 2 * u N w := by
  obtain ⟨d, hd, hdn, e⟩ := u_spec hN w
  rw [e]
  have h1 := u_le (n := 2 * N) (m := m) (d := 2 * d) (by omega) (Nat.mul_dvd_mul_left 2 hdn)
  have hc := ceil_mul_ge w d hd
  have h2 := cost_le (m := m) (d := 2 * d) (c := (w - 1) / d + 1) (by omega) (Nat.le_add_left 1 _)
    (by nlinarith)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold cost
  have : 2 * ((w - 1) / d + 1) - 1 = 2 * ((w - 1) / d) + 1 := by omega
  rw [this]; ring

/-- If k/2 < p ≤ k, then u(k, p) = k. -/
lemma u_eq_of_half {k p : ℕ} (hk : 0 < k) (hp : k < 2 * p) (hpk : p ≤ k) : u k p = k := by
  apply le_antisymm (u_le_self hk (by omega) hpk)
  apply le_u hk
  intro d hd hdk
  obtain ⟨t, rfl⟩ := hdk
  have hc := ceil_mul_ge p d hd
  set c := (p - 1) / d + 1 with hcdef
  have ht : t < 2 * c := by
    have : d * t < d * (2 * c) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have := le_cost (m := p) (d := d) (c := c) hd (by
    have := ceil_mul_lt p d (by omega)
    rw [hcdef]; simpa using this)
  calc d * t = t * d := mul_comm _ _
    _ ≤ (2 * c - 1) * d := Nat.mul_le_mul_right _ (by omega)
    _ ≤ cost p d := this

/-- If k divides N and m ≤ (q - 1)k + p, then u(2N, m) ≤ 2(q - 1)k + u(k, p). -/
lemma u_two_mul_add {N k p q m : ℕ} (hk : 0 < k) (hkN : k ∣ N) (hp : 1 ≤ p)
    (hm : m ≤ (q - 1) * k + p) : u (2 * N) m ≤ 2 * (q - 1) * k + u k p := by
  obtain ⟨d, hd, hdk, e⟩ := u_spec hk p
  rw [e]
  obtain ⟨t, rfl⟩ := hdk
  have h1 := u_le (n := 2 * N) (m := m) hd ((Dvd.intro t rfl).trans (hkN.trans
    (Dvd.intro_left 2 rfl)))
  have hc := ceil_mul_ge p d hd
  have h2 := cost_le (m := m) (d := d) (c := (q - 1) * t + ((p - 1) / d + 1)) hd
    (le_add_left (Nat.le_add_left 1 _))
    (by nlinarith)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold cost
  have : 2 * ((q - 1) * t + ((p - 1) / d + 1)) - 1 = 2 * ((q - 1) * t) + (2 * ((p - 1) / d) + 1) := by
    omega
  rw [this]; ring

/-- If 1 ≤ p ≤ 2^c and 2^c divides n, then u(n, p) ≤ 2^c. -/
lemma u_le_pow {n p c : ℕ} (hp : 1 ≤ p) (hpc : p ≤ 2 ^ c) (hdvd : 2 ^ c ∣ n) : u n p ≤ 2 ^ c := by
  have := u_le (n := n) (m := p) ((by positivity)) hdvd
  have h2 := cost_le (m := p) (d := 2 ^ c) (c := 1) ((by positivity)) le_rfl
    (by simpa using hpc)
  simp at h2; omega

/-- Cost of `m` at `k` when `⌈m/k⌉ = q`. -/
lemma cost_eq {m k q : ℕ} (hk : 0 < k) (hq : 1 ≤ q) (h1 : (q - 1) * k < m) (h2 : m ≤ q * k) :
    cost m k = (2 * q - 1) * k :=
  le_antisymm (cost_le hk hq h2) (le_cost hk h1)

/-! ### Kneser -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma ceil_le_of_mul {x a k : ℕ} (hk : 0 < k) (ha : 1 ≤ a) (h : x ≤ a * k) :
    ((x - 1) / k + 1) * k ≤ a * k := by
  apply Nat.mul_le_mul_right
  have : (x - 1) / k < a := by
    rw [Nat.div_lt_iff_lt_mul hk]
    have := Nat.mul_pos (by omega : 0 < a) hk
    omega
  omega

lemma card_add_stab_eq {X Y : Finset G} (hXY : (X + Y).Nonempty)
    [DecidableEq (G ⧸ AddAction.stabilizer G (X + Y))] (Z : Finset G) :
    #(Z + (X + Y).addStabilizer) =
      #(Z.image (QuotientAddGroup.mk' (AddAction.stabilizer G (X + Y)))) *
        #(X + Y).addStabilizer :=
  card_add_addSubgroup_eq_card_image_add_card _
    (fun _ => mem_addStabilizer_iff_mem_stabilizer hXY) Z

lemma card_stab_dvd [Finite G] (Z : Finset G) (hZ : Z.Nonempty) :
    #Z.addStabilizer ∣ Nat.card G := by
  rw [card_addStabilizer_eq_natCard hZ]
  exact AddSubgroup.card_addSubgroup_dvd_card _

lemma card_stab_pos (Z : Finset G) (hZ : Z.Nonempty) : 0 < #Z.addStabilizer :=
  card_addStabilizer_pos hZ

/-- Kneser's theorem in ceiling form. -/
lemma kneser_ceil {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ((#X - 1) / #(X + Y).addStabilizer + (#Y - 1) / #(X + Y).addStabilizer + 1) *
      #(X + Y).addStabilizer ≤ #(X + Y) := by
  set k := #(X + Y).addStabilizer
  have hk : 0 < k := card_stab_pos _ (hX.add hY)
  have h := card_add_stabilizer_add_le hX hY
  have eX := card_add_stab_eq (hX.add hY) X
  have eY := card_add_stab_eq (hX.add hY) Y
  have sX : #X ≤ #(X + (X + Y).addStabilizer) :=
    card_le_card (subset_add_left X (zero_mem_addStabilizer (hX.add hY)))
  have sY : #Y ≤ #(Y + (X + Y).addStabilizer) :=
    card_le_card (subset_add_left Y (zero_mem_addStabilizer (hX.add hY)))
  rw [eX] at sX h; rw [eY] at sY h
  have aX : 1 ≤ #(X.image (QuotientAddGroup.mk' (AddAction.stabilizer G (X + Y)))) :=
    card_pos.mpr (hX.image _)
  have aY : 1 ≤ #(Y.image (QuotientAddGroup.mk' (AddAction.stabilizer G (X + Y)))) :=
    card_pos.mpr (hY.image _)
  have cX := ceil_le_of_mul hk aX sX
  have cY := ceil_le_of_mul hk aY sY
  nlinarith

/-- `|X + X| ≥ u(|G|, |X|)`. -/
lemma u_le_card_add [Finite G] {X : Finset G} (hX : X.Nonempty) :
    u (Nat.card G) #X ≤ #(X + X) := by
  have h := kneser_ceil hX hX
  have hk := card_stab_pos _ (hX.add hX)
  refine (u_le hk (card_stab_dvd _ (hX.add hX))).trans (le_of_eq_of_le ?_ h)
  unfold cost; ring

end Plagne
