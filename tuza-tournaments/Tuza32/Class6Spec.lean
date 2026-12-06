module

public import Tuza32.Margin6
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Tuza 32, `n ≡ 6 (mod 12)`: from lean11's `FSpec n B` to `Design6`

lean11 (`DesignSpec.lean`) lays out `F(n)` on `Fin n`: `0` is `x`, `1` is `u`, and for `n ≡ 6 (mod 12)`
there is no star and no tripole (`nSpec n = 0`), so dipole `j` is the labels `2 + 4j, …, 5 + 4j` with
pairs `{2+4j, 3+4j}`, `{4+4j, 5+4j}`. `enc` sends the label `lp j r e` of `Lbl d` to `2 + 4j + 2r + e`.

* `design6_of_fspec`: an `FSpec (12t + 18) B` gives a `Design6 t` (its triangles relabelled by `enc`).
* `P_class6_fspec`: every tournament on `n ≡ 6 (mod 12)`, `n ≥ 18`, vertices has `g(n)` arc-disjoint
  transitive triangles, given `FSpec n B`.
-/

open Finset

noncomputable section

namespace Tuza32.Margin

open Tuza32 Tuza32.Spec Tuza32.Designs

variable {d : ℕ}

/-! ## Triangle kinds at the label level -/

lemma perm_acb {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α) = {a, c, b} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma perm_bca {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α) = {b, c, a} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma perm_bac {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α) = {b, a, c} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma perm_cab {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α) = {c, a, b} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma isDiag_of {j j' : Fin d} (hj : j ≠ j') {r r' : Bool} (hr : r ≠ r') (e e' r'' e'' : Bool) :
    IsDiag ({lp j r e, lp j r' e', lp j' r'' e''} : Finset (Lbl d)) := by
  cases r <;> cases r' <;> simp at hr
  · exact ⟨j, j', e, e', r'', e'', hj, rfl⟩
  · exact ⟨j, j', e', e, r'', e'', hj, perm_bac _ _ _⟩

lemma lbl_cases (v : Lbl d) : v = none ∨ v = lu ∨ ∃ j r e, v = lp j r e := by
  rcases v with _ | _ | ⟨j, r, e⟩
  · left; rfl
  · right; left; rfl
  · right; right; exact ⟨j, r, e, rfl⟩

/-- A 3-set of labels avoiding `x`, with no `M`-pair, and whose `u`-triangles meet two dipoles, is a
`u`-triangle, a diagonal triangle or a triangle on three dipoles. -/
theorem kind_of_props (B : Finset (Lbl d)) (h3 : B.card = 3) (hx : (none : Lbl d) ∉ B)
    (hM : ∀ j r, ¬ (lp j r false ∈ B ∧ lp j r true ∈ B))
    (hu : lu ∈ B → ∀ j₁ r₁ e₁ j₂ r₂ e₂, lp j₁ r₁ e₁ ∈ B → lp j₂ r₂ e₂ ∈ B →
      (lp j₁ r₁ e₁ : Lbl d) ≠ lp j₂ r₂ e₂ → j₁ ≠ j₂) :
    IsU B ∨ IsDiag B ∨ IsGen B := by
  have hpair : ∀ j r e e', lp j r e ∈ B → lp j r e' ∈ B → e ≠ e' → False := by
    intro j r e e' h1 h2 hne
    cases e <;> cases e' <;> simp at hne
    · exact hM j r ⟨h1, h2⟩
    · exact hM j r ⟨h2, h1⟩
  have hr : ∀ j r e r' e', lp j r e ∈ B → lp j r' e' ∈ B → (lp j r e : Lbl d) ≠ lp j r' e' →
      r ≠ r' := by
    rintro j r e r' e' h1 h2 hne rfl
    exact hpair j r e e' h1 h2 (fun h => hne (by rw [h]))
  obtain ⟨α, β, γ, hαβ, hαγ, hβγ, rfl⟩ := card_eq_three.1 h3
  rcases lbl_cases α with rfl | rfl | ⟨j₁, r₁, e₁, rfl⟩ <;>
  rcases lbl_cases β with rfl | rfl | ⟨j₂, r₂, e₂, rfl⟩ <;>
  rcases lbl_cases γ with rfl | rfl | ⟨j₃, r₃, e₃, rfl⟩ <;>
  first
  | (simp at hx; done)
  | exact absurd rfl hαβ
  | exact absurd rfl hαγ
  | exact absurd rfl hβγ
  | skip
  · left
    exact ⟨j₂, j₃, r₂, e₂, r₃, e₃, hu (by simp) j₂ r₂ e₂ j₃ r₃ e₃ (by simp) (by simp) hβγ, rfl⟩
  · left
    exact ⟨j₁, j₃, r₁, e₁, r₃, e₃, hu (by simp) j₁ r₁ e₁ j₃ r₃ e₃ (by simp) (by simp) hαγ,
      perm_bac _ _ _⟩
  · left
    exact ⟨j₁, j₂, r₁, e₁, r₂, e₂, hu (by simp) j₁ r₁ e₁ j₂ r₂ e₂ (by simp) (by simp) hαβ,
      perm_cab _ _ _⟩
  · by_cases h12 : j₁ = j₂ <;> by_cases h13 : j₁ = j₃ <;> by_cases h23 : j₂ = j₃
    · subst h12 h13
      have a := hr j₁ r₁ e₁ r₂ e₂ (by simp) (by simp) hαβ
      have b := hr j₁ r₁ e₁ r₃ e₃ (by simp) (by simp) hαγ
      have c := hr j₁ r₂ e₂ r₃ e₃ (by simp) (by simp) hβγ
      cases r₁ <;> cases r₂ <;> cases r₃ <;> simp at a b c
    · exact absurd (h12.symm.trans h13) h23
    · exact absurd (h12.trans h23) h13
    · subst h12
      right; left
      exact isDiag_of h13 (hr j₁ r₁ e₁ r₂ e₂ (by simp) (by simp) hαβ) _ _ _ _
    · exact absurd (h13.trans h23.symm) h12
    · subst h13
      right; left
      rw [perm_acb]
      exact isDiag_of h12 (hr j₁ r₁ e₁ r₃ e₃ (by simp) (by simp) hαγ) _ _ _ _
    · subst h23
      right; left
      rw [perm_bca]
      exact isDiag_of (Ne.symm h12) (hr j₂ r₂ e₂ r₃ e₃ (by simp) (by simp) hβγ) _ _ _ _
    · right; right
      exact ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, rfl⟩

/-! ## The encoding of labels into lean11's layout -/

/-- `x ↦ 0`, `u ↦ 1`, `lp j r e ↦ 2 + 4j + 2r + e`. -/
def enc : Lbl d → ℕ
  | none => 0
  | some none => 1
  | some (some (j, r, e)) => 2 + 4 * j.val + 2 * r.toNat + e.toNat

lemma enc_lt (v : Lbl d) : enc v < 4 * d + 2 := by
  rcases v with _ | _ | ⟨j, r, e⟩
  · simp [enc]
  · simp [enc]
  · have := j.isLt
    have h1 := Bool.toNat_le r
    have h2 := Bool.toNat_le e
    simp only [enc]; omega

lemma enc_injective : Function.Injective (enc : Lbl d → ℕ) := by
  intro v w h
  rcases v with _ | _ | ⟨j, r, e⟩ <;> rcases w with _ | _ | ⟨j', r', e'⟩ <;> simp only [enc] at h <;>
    try omega
  · rfl
  · rfl
  · have : j.val = j'.val ∧ r = r' ∧ e = e' := by
      cases r <;> cases r' <;> cases e <;> cases e' <;> simp at h ⊢ <;> omega
    obtain ⟨h1, rfl, rfl⟩ := this
    rw [Fin.ext h1]

/-- The labels of `Lbl d` as `Fin n`, `n = 4d + 2`. -/
def encE {n : ℕ} (hn : 4 * d + 2 = n) : Lbl d ≃ Fin n :=
  Equiv.ofBijective (fun v => ⟨enc v, hn ▸ enc_lt v⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v w h => enc_injective (congrArg Fin.val h), ?_⟩
    rw [card_Lbl, Fintype.card_fin, hn])

@[simp] lemma encE_val {n : ℕ} (hn : 4 * d + 2 = n) (v : Lbl d) : (encE hn v).val = enc v := rfl

/-! ## Facts about the class-6 layout -/

lemma nSpec6 (t : ℕ) : nSpec (12 * t + 18) = 0 := by
  have h6 : (12 * t + 18) % 6 = 0 := by omega
  have h2 : ((12 * t + 18 - 2) / 2 - 0) % 2 = 0 := by omega
  simp only [nSpec, nStar, nTri, nPairs, h6]
  simp <;> omega

lemma cid_enc (t : ℕ) (j : ℕ) (r e : Bool) :
    cid (12 * t + 18) (2 + 4 * j + 2 * r.toNat + e.toNat) = 2 + j := by
  have h1 := Bool.toNat_le r
  have h2 := Bool.toNat_le e
  unfold cid pidx
  rw [nSpec6, show nStar (12 * t + 18) = 0 by
    have := nSpec6 t; unfold nSpec at this; omega]
  simp only [Nat.not_lt_zero, if_false, Nat.sub_zero]
  omega

lemma tOf6 (t : ℕ) : tOf (12 * t + 18) = t := by
  unfold tOf
  rw [show (12 * t + 18) % 12 = 6 by omega]
  show (12 * t + 18 - 2 - 16) / 12 = t
  omega

lemma want6 (t : ℕ) (k : Key) : want (12 * t + 18) k = evalTab (table 6) t k := by
  unfold want
  rw [show (12 * t + 18) % 12 = 6 by omega, tOf6]

/-! ## Keys of the three kinds -/

def KU : Key := K [] true [1, 1]
def KD : Key := K [] false [2, 1]
def KG : Key := K [] false [1, 1, 1]

lemma KU_ne_KD : KU ≠ KD := by simp [KU, KD, K]
lemma KU_ne_KG : KU ≠ KG := by simp [KU, KG, K]
lemma KD_ne_KG : KD ≠ KG := by
  intro h
  have := congrArg (fun k : Key => Multiset.card k.2.2) h
  simp [KD, KG, K] at this

lemma want6_U (t : ℕ) : want (12 * t + 18) KU = 8 + 6 * t := by
  rw [want6]
  simp [evalTab, table, KU_ne_KG.symm, KU_ne_KD.symm, show K [] true [1, 1] = KU from rfl,
    show K [] false [2, 1] = KD from rfl, show K [] false [1, 1, 1] = KG from rfl]
  try ring

lemma want6_D (t : ℕ) : want (12 * t + 18) KD = 8 + 6 * t := by
  rw [want6]
  simp [evalTab, table, KD_ne_KG.symm, KU_ne_KD, show K [] true [1, 1] = KU from rfl,
    show K [] false [2, 1] = KD from rfl, show K [] false [1, 1, 1] = KG from rfl]
  try ring

lemma want6_G (t : ℕ) : want (12 * t + 18) KG = 24 + 50 * t + 24 * t ^ 2 := by
  rw [want6]
  simp [evalTab, table, KD_ne_KG, KU_ne_KG, show K [] true [1, 1] = KU from rfl,
    show K [] false [2, 1] = KD from rfl, show K [] false [1, 1, 1] = KG from rfl]
  try ring

/-! ## `tkey` of the three kinds -/

/-- `tkey` for class 6 (no special pairs): no special part, `u ∈ ms`, and the dipole multiplicities. -/
lemma tkey_eq (t : ℕ) (ms : Multiset ℕ) :
    tkey (12 * t + 18) ms = (0, decide (1 ∈ ms),
      ((ms.filter (2 ≤ ·)).map (cid (12 * t + 18))).dedup.map
        (fun j => ((ms.filter (2 ≤ ·)).map (cid (12 * t + 18))).count j)) := by
  have e1 : ms.filter (fun v => 2 ≤ v ∧ pidx v < nSpec (12 * t + 18)) = 0 :=
    Multiset.filter_eq_nil.2 (fun a _ h => by rw [nSpec6] at h; omega)
  have e2 : ms.filter (fun v => 2 ≤ v ∧ nSpec (12 * t + 18) ≤ pidx v) = ms.filter (2 ≤ ·) :=
    Multiset.filter_congr (fun a _ => by rw [nSpec6]; omega)
  unfold tkey
  simp only [e1, e2, Multiset.map_zero]

lemma tkey_U (t : ℕ) (v w : ℕ) (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hc : cid (12 * t + 18) v ≠ cid (12 * t + 18) w) :
    tkey (12 * t + 18) (1 ::ₘ v ::ₘ {w}) = KU := by
  rw [tkey_eq]
  have hf : Multiset.filter (2 ≤ ·) (1 ::ₘ v ::ₘ {w}) = v ::ₘ {w} := by
    rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_pos _ hv,
      Multiset.filter_singleton, if_pos hw]
  rw [hf]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [Multiset.dedup_cons_of_notMem (by simpa using hc), Multiset.dedup_singleton]
  simp [KU, K, Multiset.count_cons, Multiset.count_singleton, hc, Ne.symm hc] <;> rfl

lemma tkey_D (t : ℕ) (v₁ v₂ w : ℕ) (h1 : 2 ≤ v₁) (h2 : 2 ≤ v₂) (hw : 2 ≤ w)
    (hc12 : cid (12 * t + 18) v₁ = cid (12 * t + 18) v₂)
    (hc : cid (12 * t + 18) v₁ ≠ cid (12 * t + 18) w) :
    tkey (12 * t + 18) (v₁ ::ₘ v₂ ::ₘ {w}) = KD := by
  rw [tkey_eq]
  have hf : Multiset.filter (2 ≤ ·) (v₁ ::ₘ v₂ ::ₘ {w}) = v₁ ::ₘ v₂ ::ₘ {w} := by
    rw [Multiset.filter_cons_of_pos _ h1, Multiset.filter_cons_of_pos _ h2,
      Multiset.filter_singleton, if_pos hw]
  have h1n : 1 ∉ v₁ ::ₘ v₂ ::ₘ {w} := by simp; omega
  rw [hf, decide_eq_false h1n]
  simp only [Multiset.map_cons, Multiset.map_singleton, ← hc12]
  rw [Multiset.dedup_cons_of_mem (by simp), Multiset.dedup_cons_of_notMem (by simpa using hc),
    Multiset.dedup_singleton]
  simp [KD, K, Multiset.count_cons, Multiset.count_singleton, hc, Ne.symm hc] <;> rfl

lemma tkey_G (t : ℕ) (v₁ v₂ v₃ : ℕ) (h1 : 2 ≤ v₁) (h2 : 2 ≤ v₂) (h3 : 2 ≤ v₃)
    (hc12 : cid (12 * t + 18) v₁ ≠ cid (12 * t + 18) v₂)
    (hc13 : cid (12 * t + 18) v₁ ≠ cid (12 * t + 18) v₃)
    (hc23 : cid (12 * t + 18) v₂ ≠ cid (12 * t + 18) v₃) :
    tkey (12 * t + 18) (v₁ ::ₘ v₂ ::ₘ {v₃}) = KG := by
  rw [tkey_eq]
  have hf : Multiset.filter (2 ≤ ·) (v₁ ::ₘ v₂ ::ₘ {v₃}) = v₁ ::ₘ v₂ ::ₘ {v₃} := by
    rw [Multiset.filter_cons_of_pos _ h1, Multiset.filter_cons_of_pos _ h2,
      Multiset.filter_singleton, if_pos h3]
  have h1n : 1 ∉ v₁ ::ₘ v₂ ::ₘ {v₃} := by simp; omega
  rw [hf, decide_eq_false h1n]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [Multiset.dedup_cons_of_notMem (by simp [hc12, hc13]),
    Multiset.dedup_cons_of_notMem (by simpa using hc23), Multiset.dedup_singleton]
  simp [KG, K, Multiset.count_cons, Multiset.count_singleton, hc12, hc13, hc23, Ne.symm hc12,
    Ne.symm hc13, Ne.symm hc23] <;> rfl

/-! ## The adapter -/

lemma val_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).val = a ::ₘ b ::ₘ {c} := by
  rw [insert_val_of_notMem (by simp [hab, hac]), insert_val_of_notMem (by simp [hbc])]
  rfl

section Adapter

variable (t : ℕ)

abbrev E6 : Lbl (3 * t + 4) ≃ Fin (12 * t + 18) := encE (by ring)

@[simp] lemma E6_val (v : Lbl (3 * t + 4)) : (E6 t v).val = enc v := rfl

/-- Relabel a block of `Fin (12t + 18)` by `Lbl (3t + 4)`. -/
def pull (b : Finset (Fin (12 * t + 18))) : Finset (Lbl (3 * t + 4)) :=
  b.map (E6 t).symm.toEmbedding

lemma mem_pull {b : Finset (Fin (12 * t + 18))} {v : Lbl (3 * t + 4)} : v ∈ pull t b ↔ E6 t v ∈ b := by
  unfold pull; rw [mem_map_equiv, Equiv.symm_symm]

lemma pull_push (B' : Finset (Lbl (3 * t + 4))) : pull t (B'.map (E6 t).toEmbedding) = B' := by
  ext v; rw [mem_pull, mem_map_equiv, Equiv.symm_apply_apply]

lemma push_pull (b : Finset (Fin (12 * t + 18))) : (pull t b).map (E6 t).toEmbedding = b := by
  ext v; rw [mem_map_equiv, mem_pull, Equiv.apply_symm_apply]

lemma ttype_eq (b : Finset (Fin (12 * t + 18))) {α β γ : Lbl (3 * t + 4)} (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) (h : pull t b = {α, β, γ}) :
    ttype (12 * t + 18) b = tkey (12 * t + 18) (enc α ::ₘ enc β ::ₘ {enc γ}) := by
  rw [← push_pull t b, h]
  unfold ttype
  rw [map_val, val_three hαβ hαγ hβγ]
  simp only [Multiset.map_cons, Multiset.map_singleton, Equiv.coe_toEmbedding, E6_val]

lemma adj6 {b : Finset (Fin (12 * t + 18))} (hb : b.card = 3 ∧ ∀ x ∈ b, ∀ y ∈ b, x ≠ y →
    (fGraph (12 * t + 18)).Adj x y) {x y : Fin (12 * t + 18)} (hx : x ∈ b) (hy : y ∈ b)
    (hxy : x ≠ y) : Req (12 * t + 18) (min x.val y.val) (max x.val y.val) :=
  hb.2 x hx y hy hxy

theorem kind_pull {B : Finset (Finset (Fin (12 * t + 18)))} (h : FSpec (12 * t + 18) B)
    {b : Finset (Fin (12 * t + 18))} (hb : b ∈ B) :
    IsU (pull t b) ∨ IsDiag (pull t b) ∨ IsGen (pull t b) := by
  have hb' := h.td.1 b hb
  apply kind_of_props
  · unfold pull; rw [card_map]; exact hb'.1
  · intro hn
    rw [mem_pull] at hn
    obtain ⟨y, hy, hy0⟩ := exists_mem_ne (by rw [hb'.1]; norm_num) (E6 t none)
    have := adj6 t hb' hn hy (Ne.symm hy0)
    have h1 := this.1
    simp only [E6_val, enc] at h1
    omega
  · rintro j r ⟨h1, h2⟩
    rw [mem_pull] at h1 h2
    have hne : E6 t (lp j r false) ≠ E6 t (lp j r true) := by
      intro e; exact absurd ((E6 t).injective e) (by simp [lp])
    have hR := adj6 t hb' h1 h2 hne
    simp only [E6_val, lp, enc, Bool.toNat_false, Bool.toNat_true] at hR
    apply hR.2.2.2.1
    refine ⟨by omega, ?_⟩
    unfold pidx; omega
  · intro hu j₁ r₁ e₁ j₂ r₂ e₂ h1 h2 hne hj
    subst hj
    rw [mem_pull] at hu h1 h2
    have := h.ucond b hb (E6 t lu) hu (by simp only [E6_val, lu, enc]) _ h1 _ h2
      (fun e => hne ((E6 t).injective e)) (by simp only [E6_val, lp, enc]; omega)
      (by simp only [E6_val, lp, enc]; omega)
    apply this
    simp only [E6_val, lp, enc]
    rw [cid_enc, cid_enc]

theorem key_pull {B : Finset (Finset (Fin (12 * t + 18)))} (h : FSpec (12 * t + 18) B)
    {b : Finset (Fin (12 * t + 18))} (hb : b ∈ B) :
    (IsU (pull t b) → ttype (12 * t + 18) b = KU) ∧
      (IsDiag (pull t b) → ttype (12 * t + 18) b = KD) ∧
      (IsGen (pull t b) → ttype (12 * t + 18) b = KG) := by
  have hb' := h.td.1 b hb
  have hcard : (pull t b).card = 3 := by unfold pull; rw [card_map]; exact hb'.1
  refine ⟨fun hU => ?_, fun hD => ?_, fun hG => ?_⟩
  · obtain ⟨j₁, j₂, r₁, e₁, r₂, e₂, h12, hB⟩ := hU
    have q12 : (lu : Lbl (3 * t + 4)) ≠ lp j₁ r₁ e₁ := by simp [lp, lu]
    have q13 : (lu : Lbl (3 * t + 4)) ≠ lp j₂ r₂ e₂ := by simp [lp, lu]
    have q23 : (lp j₁ r₁ e₁ : Lbl (3 * t + 4)) ≠ lp j₂ r₂ e₂ := by simp [lp, h12]
    rw [ttype_eq t b q12 q13 q23 hB]
    apply tkey_U
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
      intro e; exact h12 (Fin.ext (by omega))
  · obtain ⟨j, j', e₁, e₂, r', e', hj, hB⟩ := hD
    have q12 : (lp j false e₁ : Lbl (3 * t + 4)) ≠ lp j true e₂ := by simp [lp]
    have q13 : (lp j false e₁ : Lbl (3 * t + 4)) ≠ lp j' r' e' := by simp [lp, hj]
    have q23 : (lp j true e₂ : Lbl (3 * t + 4)) ≠ lp j' r' e' := by simp [lp, hj]
    rw [ttype_eq t b q12 q13 q23 hB]
    apply tkey_D
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
      intro e; exact hj (Fin.ext (by omega))
  · obtain ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, hB⟩ := hG
    have q12 : (lp j₁ r₁ e₁ : Lbl (3 * t + 4)) ≠ lp j₂ r₂ e₂ := by simp [lp, h12]
    have q13 : (lp j₁ r₁ e₁ : Lbl (3 * t + 4)) ≠ lp j₃ r₃ e₃ := by simp [lp, h13]
    have q23 : (lp j₂ r₂ e₂ : Lbl (3 * t + 4)) ≠ lp j₃ r₃ e₃ := by simp [lp, h23]
    rw [ttype_eq t b q12 q13 q23 hB]
    apply tkey_G
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; omega
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
      intro e; exact h12 (Fin.ext (by omega))
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
      intro e; exact h13 (Fin.ext (by omega))
    · simp only [lp, enc]; rw [cid_enc, cid_enc]
      intro e; exact h23 (Fin.ext (by omega))

lemma kinds_excl {B : Finset (Finset (Fin (12 * t + 18)))} (h : FSpec (12 * t + 18) B)
    {b : Finset (Fin (12 * t + 18))} (hb : b ∈ B) :
    (ttype (12 * t + 18) b = KU → IsU (pull t b)) ∧
      (ttype (12 * t + 18) b = KD → IsDiag (pull t b)) := by
  obtain ⟨k1, k2, k3⟩ := key_pull t h hb
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rcases kind_pull t h hb with h1 | h1 | h1
    · exact h1
    · exact absurd (hk.symm.trans (k2 h1)) KU_ne_KD
    · exact absurd (hk.symm.trans (k3 h1)) KU_ne_KG
  · rcases kind_pull t h hb with h1 | h1 | h1
    · exact absurd (hk.symm.trans (k1 h1)) KU_ne_KD.symm
    · exact h1
    · exact absurd (hk.symm.trans (k3 h1)) KD_ne_KG

lemma pull_injective : Function.Injective (pull t) := by
  intro b b' e
  rw [← push_pull t b, ← push_pull t b', e]

open scoped Classical in
/-- **The adapter.** lean11's `FSpec (12t + 18) B` gives the design hypothesis `Design6 t`. -/
theorem design6_of_fspec {B : Finset (Finset (Fin (12 * t + 18)))} (h : FSpec (12 * t + 18) B) :
    Nonempty (Design6 t) := by
  have hcnt := h.counts
  let f : Finset (Fin (12 * t + 18)) ↪ Finset (Lbl (3 * t + 4)) := ⟨pull t, pull_injective t⟩
  have hU : (B.filter fun b => IsU (pull t b)) = B.filter fun b => ttype (12 * t + 18) b = KU :=
    filter_congr fun b hb => ⟨(key_pull t h hb).1, (kinds_excl t h hb).1⟩
  have hD : (B.filter fun b => IsDiag (pull t b)) = B.filter fun b => ttype (12 * t + 18) b = KD :=
    filter_congr fun b hb => ⟨(key_pull t h hb).2.1, (kinds_excl t h hb).2⟩
  have cU := hcnt KU
  have cD := hcnt KD
  have cG := hcnt KG
  rw [want6_U] at cU
  rw [want6_D] at cD
  rw [want6_G] at cG
  have hall : B.card = (B.filter fun b => ttype (12 * t + 18) b = KU).card +
      (B.filter fun b => ttype (12 * t + 18) b = KD).card +
      (B.filter fun b => ttype (12 * t + 18) b = KG).card := by
    rw [card_eq_sum_card_fiberwise (f := ttype (12 * t + 18)) (t := {KU, KD, KG}) (fun b hb => by
      obtain ⟨k1, k2, k3⟩ := key_pull t h hb
      rcases kind_pull t h hb with h1 | h1 | h1
      · simp [k1 h1]
      · simp [k2 h1]
      · simp [k3 h1])]
    rw [sum_insert (by simp [KU_ne_KD, KU_ne_KG]), sum_insert (by simp [KD_ne_KG]), sum_singleton,
      add_assoc]
  refine ⟨{ tris := B.map f, inter := ?_, kind := ?_, cardU := ?_, cardDiag := ?_, card := ?_ }⟩
  · intro B₁ h₁ B₂ h₂ hne
    obtain ⟨b₁, hb₁, rfl⟩ := mem_map.1 h₁
    obtain ⟨b₂, hb₂, rfl⟩ := mem_map.1 h₂
    have hb : b₁ ≠ b₂ := fun e => hne (by rw [e])
    show (pull t b₁ ∩ pull t b₂).card ≤ 1
    unfold pull
    rw [← map_inter, card_map, card_le_one]
    intro x hx y hy
    by_contra hxy
    rw [mem_inter] at hx hy
    have hadj := (h.td.1 b₁ hb₁).2 x hx.1 y hy.1 hxy
    obtain ⟨c, -, hc⟩ := h.td.2 x y hadj
    exact hb ((hc b₁ ⟨hb₁, hx.1, hy.1⟩).trans (hc b₂ ⟨hb₂, hx.2, hy.2⟩).symm)
  · intro B₁ h₁
    obtain ⟨b, hb, rfl⟩ := mem_map.1 h₁
    exact kind_pull t h hb
  · rw [filter_map, card_map]
    show (B.filter fun b => IsU (pull t b)).card = _
    rw [hU]; omega
  · rw [filter_map, card_map]
    show (B.filter fun b => IsDiag (pull t b)).card = _
    rw [hD]; omega
  · rw [card_map]
    have e : (B.card : ℤ) = 24 * (t : ℤ) ^ 2 + 62 * t + 40 := by
      rw [hall]; push_cast; rw [cU, cD, cG]; ring
    exact_mod_cast e

end Adapter

/-- **`P(n)` for `n ≡ 6 (mod 12)`, `n ≥ 18`, given lean11's design `FSpec n B`.** -/
theorem P_class6_fspec (n : ℕ) (hn : n % 12 = 6) (h18 : 18 ≤ n) {B : Finset (Finset (Fin n))}
    (h : FSpec n B) : NuLB n (gN n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 18 := ⟨(n - 18) / 12, by omega⟩
  obtain ⟨D⟩ := design6_of_fspec t h
  exact P_class6_design t D

end Tuza32.Margin

end
