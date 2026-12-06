module

public import Tuza32.DesignSpec
public import Tuza32.Margin2

@[expose] public section

/-! The residue-two design has no special clusters. Interpret the labels of `FSpec` as
`x`, `u`, and consecutive groups of four; transport the triangle decomposition and its counts. -/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin

open Tuza32.Spec Tuza32.Designs

abbrev order2 (t : ℕ) := 12 * t + 2

def encode (t : ℕ) : Lbl (3 * t) → Fin (order2 t)
  | none => ⟨0, by dsimp [order2]; omega⟩
  | some none => ⟨1, by dsimp [order2]; omega⟩
  | some (some (j, r, e)) => ⟨2 + 4 * j.val + 2 * r.toNat + e.toNat, by
      have := j.isLt
      dsimp [order2]
      cases r <;> cases e <;> simp <;> omega⟩

noncomputable def labelEquiv (t : ℕ) : Lbl (3 * t) ≃ Fin (order2 t) :=
  Equiv.ofBijective (encode t) (by
    rw [Fintype.bijective_iff_injective_and_card, card_Lbl, Fintype.card_fin]
    refine ⟨?_, by dsimp [order2]; omega⟩
    rintro (_ | (_ | ⟨j, r, e⟩)) (_ | (_ | ⟨k, s, f⟩)) h <;>
      have H := congrArg Fin.val h <;> simp only [encode] at H
    all_goals first | rfl | omega | (cases r <;> cases e <;> simp at H <;> omega) |
      (cases s <;> cases f <;> simp at H <;> omega) |
      (cases r <;> cases e <;> cases s <;> cases f <;>
        simp only [Bool.toNat_false, Bool.toNat_true] at H <;>
        first | omega | (congr 4; exact Fin.ext (by omega))))

lemma val_lp {t : ℕ} (j : Fin (3 * t)) (r e : Bool) :
    (labelEquiv t (lp j r e)).val = 2 + 4 * j.val + 2 * r.toNat + e.toNat := rfl

lemma two_le_lp {t : ℕ} (j : Fin (3 * t)) (r e : Bool) :
    2 ≤ (labelEquiv t (lp j r e)).val := by rw [val_lp]; omega

lemma no_star (t : ℕ) : nStar (order2 t) = 0 := by
  rw [nStar, ite_eq_right (by dsimp [order2]; omega)]

lemma no_special (t : ℕ) : nSpec (order2 t) = 0 := by
  rw [nSpec, nTri, no_star, ite_eq_right (by dsimp [nPairs, order2]; omega)]

lemma pidx_lp {t : ℕ} (j : Fin (3 * t)) (r e : Bool) :
    pidx (labelEquiv t (lp j r e)).val = 2 * j.val + r.toNat := by
  rw [pidx, val_lp]
  cases e <;> simp <;> omega

lemma cid_lp {t : ℕ} (j : Fin (3 * t)) (r e : Bool) :
    cid (order2 t) (labelEquiv t (lp j r e)).val = 2 + j.val := by
  simp only [cid, no_star, no_special, Nat.not_lt_zero, ite_false, Nat.sub_zero, pidx_lp]
  cases r <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)

abbrev graph2 (t : ℕ) := (fGraph (order2 t)).comap (labelEquiv t)

lemma adj_no_anchor {t : ℕ} {a b : Lbl (3 * t)} (h : (graph2 t).Adj a b) : a ≠ none := by
  rintro rfl
  have h1 : 1 ≤ min 0 (labelEquiv t b).val := h.1
  simp at h1

lemma adj_diff_pair {t : ℕ} {j k : Fin (3 * t)} {r e s f : Bool}
    (h : (graph2 t).Adj (lp j r e) (lp k s f)) : j ≠ k ∨ r ≠ s := by
  by_contra! hn
  obtain ⟨rfl, rfl⟩ := hn
  have h1 := two_le_lp j r e
  have h2 := two_le_lp j r f
  have hp := (pidx_lp j r e).trans (pidx_lp j r f).symm
  apply h.2.2.2.1
  rcases le_total (labelEquiv t (lp j r e)).val (labelEquiv t (lp j r f)).val with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact ⟨h1, hp⟩
  · rw [min_eq_right hle, max_eq_left hle]; exact ⟨h2, hp.symm⟩

lemma perm_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by ext; simp; tauto

lemma swap_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by ext; simp; tauto

lemma diag_of_repeat {t : ℕ} {j k : Fin (3 * t)} {r e s f v g : Bool}
    (h₁ : (graph2 t).Adj (lp j r e) (lp j s f))
    (h₂ : (graph2 t).Adj (lp j r e) (lp k v g))
    (h₃ : (graph2 t).Adj (lp j s f) (lp k v g)) :
    IsDiag ({lp j r e, lp j s f, lp k v g} : Finset (Lbl (3 * t))) := by
  have hrs := (adj_diff_pair h₁).resolve_left (not_not_intro rfl)
  have hjk : j ≠ k := by
    rintro rfl
    have hrv := (adj_diff_pair h₂).resolve_left (not_not_intro rfl)
    have hsv := (adj_diff_pair h₃).resolve_left (not_not_intro rfl)
    cases r <;> cases s <;> cases v <;> simp_all
  cases r <;> cases s
  · exact (hrs rfl).elim
  · exact ⟨j, k, e, f, v, g, hjk, rfl⟩
  · exact ⟨j, k, f, e, v, g, hjk, swap_three _ _ _⟩
  · exact (hrs rfl).elim

lemma block_kind {t : ℕ} {b : Finset (Lbl (3 * t))}
    (hcard : b.card = 3)
    (hadj : ∀ x ∈ b, ∀ y ∈ b, x ≠ y → (graph2 t).Adj x y)
    (hu : ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ≠ lu → y ≠ lu →
      lu ∈ b → cid (order2 t) (labelEquiv t x).val ≠ cid (order2 t) (labelEquiv t y).val) :
    IsU b ∨ IsDiag b ∨ IsGen b := by
  have hnone (x : Lbl (3 * t)) (hx : x ∈ b) : x ≠ none := by
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < b.card) x
    exact adj_no_anchor (hadj x hx y hy hyx.symm)
  have dipole (x : Lbl (3 * t)) (hx : x ∈ b) (hx' : x ≠ lu) : ∃ j r e, x = lp j r e := by
    rcases x with _ | (_ | ⟨j, r, e⟩)
    · exact (hnone _ hx rfl).elim
    · exact (hx' rfl).elim
    · exact ⟨j, r, e, rfl⟩
  by_cases h : lu ∈ b
  · obtain ⟨x, y, hxy, hb⟩ := card_eq_two.1 (show (b.erase lu).card = 2 by rw [card_erase_of_mem h, hcard])
    have hx : x ∈ b.erase lu := by rw [hb]; simp
    have hy : y ∈ b.erase lu := by rw [hb]; simp
    obtain ⟨hx', hx⟩ := mem_erase.1 hx
    obtain ⟨hy', hy⟩ := mem_erase.1 hy
    obtain ⟨j, r, e, rfl⟩ := dipole x hx hx'
    obtain ⟨k, s, f, rfl⟩ := dipole y hy hy'
    have hcid := hu _ hx _ hy hxy hx' hy' h
    rw [cid_lp, cid_lp] at hcid
    exact Or.inl ⟨j, k, r, e, s, f, fun he => hcid (he ▸ rfl), by rw [← insert_erase h, hb]⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, hb⟩ := card_eq_three.1 hcard
    have hx : x ∈ b := by rw [hb]; simp
    have hy : y ∈ b := by rw [hb]; simp
    have hz : z ∈ b := by rw [hb]; simp
    obtain ⟨j, r, e, rfl⟩ := dipole x hx (fun he => h (he ▸ hx))
    obtain ⟨k, s, f, rfl⟩ := dipole y hy (fun he => h (he ▸ hy))
    obtain ⟨l, v, g, rfl⟩ := dipole z hz (fun he => h (he ▸ hz))
    have A := hadj _ hx _ hy hxy
    have B := hadj _ hx _ hz hxz
    have C := hadj _ hy _ hz hyz
    by_cases hjk : j = k
    · subst k; rw [hb]; exact Or.inr (Or.inl (diag_of_repeat A B C))
    by_cases hjl : j = l
    · subst l
      rw [hb, ← perm_three (lp j v g) (lp j r e) (lp k s f)]
      exact Or.inr (Or.inl (diag_of_repeat B.symm C.symm A))
    by_cases hkl : k = l
    · subst l
      rw [hb, perm_three]
      exact Or.inr (Or.inl (diag_of_repeat C A.symm B.symm))
    exact Or.inr (Or.inr ⟨j, k, l, r, e, s, f, v, g, hjk, hjl, hkl, hb⟩)

def ku : Key := K [] true [1, 1]
def kd : Key := K [] false [2, 1]
def kg : Key := K [] false [1, 1, 1]

noncomputable def key2 {t : ℕ} (b : Finset (Lbl (3 * t))) : Key :=
  ttype (order2 t) (b.map (labelEquiv t).toEmbedding)

lemma key2_three {t : ℕ} {a b c : Lbl (3 * t)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    key2 ({a, b, c} : Finset (Lbl (3 * t))) = tkey (order2 t)
      ((labelEquiv t a).val ::ₘ (labelEquiv t b).val ::ₘ (labelEquiv t c).val ::ₘ 0) := by
  unfold key2 ttype
  simp only [map_insert, map_singleton, Equiv.toEmbedding_apply]
  rw [insert_val_of_notMem (by simp [hab, hac]), insert_val_of_notMem (by simp [hbc])]
  rfl

lemma key_U {t : ℕ} {b : Finset (Lbl (3 * t))} (h : IsU b) : key2 b = ku := by
  obtain ⟨j, k, r, e, s, f, hjk, rfl⟩ := h
  rw [key2_three (by simp [lu, lp]) (by simp [lu, lp]) (by simp [lp, hjk])]
  have hu : (labelEquiv t lu).val = 1 := rfl
  have nd : ((2 + j.val) ::ₘ (2 + k.val) ::ₘ (0 : Multiset ℕ)).Nodup := by
    simp [Multiset.nodup_cons, Fin.val_inj, hjk]
  simp [-Multiset.cons_zero, tkey, no_special, hu, two_le_lp, show ∀ m : ℕ, 2 ≤ m → 1 ≠ m by omega,
    cid_lp, nd.dedup, Multiset.count_cons, Fin.val_inj, hjk, hjk.symm, ku, K]
  rfl

lemma key_D {t : ℕ} {b : Finset (Lbl (3 * t))} (h : IsDiag b) : key2 b = kd := by
  obtain ⟨j, k, e, f, v, g, hjk, rfl⟩ := h
  rw [key2_three (by simp [lp]) (by simp [lp, hjk]) (by simp [lp, hjk])]
  have nd : ((2 + j.val) ::ₘ (2 + k.val) ::ₘ (0 : Multiset ℕ)).Nodup := by
    simp [Multiset.nodup_cons, Fin.val_inj, hjk]
  simp [-Multiset.cons_zero, tkey, no_special, two_le_lp, show ∀ m : ℕ, 2 ≤ m → 1 ≠ m by omega,
    cid_lp, nd.dedup, Multiset.count_cons, Fin.val_inj, hjk, hjk.symm, kd, K]
  rfl

lemma key_G {t : ℕ} {b : Finset (Lbl (3 * t))} (h : IsGen b) : key2 b = kg := by
  obtain ⟨j, k, l, r, e, s, f, v, g, hjk, hjl, hkl, rfl⟩ := h
  rw [key2_three (by simp [lp, hjk]) (by simp [lp, hjl]) (by simp [lp, hkl])]
  have nd : ((2 + j.val) ::ₘ (2 + k.val) ::ₘ (2 + l.val) ::ₘ (0 : Multiset ℕ)).Nodup := by
    simp [Multiset.nodup_cons, Fin.val_inj, hjk, hjl, hkl]
  simp [-Multiset.cons_zero, tkey, no_special, two_le_lp, show ∀ m : ℕ, 2 ≤ m → 1 ≠ m by omega,
    cid_lp, nd.dedup, Multiset.count_cons, Fin.val_inj, hjk, hjl, hkl, hjk.symm, hjl.symm, hkl.symm, kg, K]
  rfl

lemma ku_ne_kd : ku ≠ kd := by decide
lemma ku_ne_kg : ku ≠ kg := by decide
lemma kd_ne_kg : kd ≠ kg := by decide

lemma want2 (t : ℕ) : want (order2 t) ku = 6 * (t : ℤ) ∧
    want (order2 t) kd = 6 * (t : ℤ) ∧ want (order2 t) kg = 24 * (t : ℤ) ^ 2 - 14 * (t : ℤ) := by
  have hn : order2 t % 12 = 2 := by dsimp [order2]; omega
  have ht : tOf (order2 t) = t := by
    unfold tOf
    rw [hn, show schS 2 = 0 from rfl]
    dsimp [order2]
    omega
  simp only [want, hn, ht, table, evalTab, show K [] true [1, 1] = ku from rfl,
    show K [] false [2, 1] = kd from rfl, show K [] false [1, 1, 1] = kg from rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq_self, ite_true,
    ite_eq_right ku_ne_kd, ite_eq_right ku_ne_kg, ite_eq_right kd_ne_kg, ite_eq_right ku_ne_kd.symm,
    ite_eq_right ku_ne_kg.symm, ite_eq_right kd_ne_kg.symm]
  exact ⟨by ring, by ring, by ring⟩

/-- Transport the filled design for `12t + 2` to the labels and counts used by `P_class2`. -/
noncomputable def design2OfFSpec {t : ℕ} {B : Finset (Finset (Fin (12 * t + 2)))}
    (D : FSpec (12 * t + 2) B) : Design2 t := by
  let e := labelEquiv t
  let C := relabel e.symm B
  have hC : IsTriangleDecomposition (graph2 t) C := by
    simpa only [Equiv.symm_symm] using D.td.equiv e.symm
  have hmap (b : Finset (Fin (order2 t))) : (b.map e.symm.toEmbedding).map e.toEmbedding = b := by
    ext v; simp [mem_map_equiv]
  have hcount (k : Key) : ((C.filter (fun b => key2 b = k)).card : ℤ) = want (order2 t) k := by
    dsimp only [C, relabel]
    rw [filter_map, card_map]
    simpa only [Function.comp_apply, Function.Embedding.coeFn_mk, key2, ← show e = labelEquiv t from rfl,
      hmap] using D.counts k
  have hkind (b : Finset (Lbl (3 * t))) (hb : b ∈ C) : IsU b ∨ IsDiag b ∨ IsGen b := by
    refine block_kind (hC.1 b hb).1 (hC.1 b hb).2 ?_
    intro x hx y hy hxy hx' hy' hu
    have hback : b.map e.toEmbedding ∈ B := by
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      simpa only [Function.Embedding.coeFn_mk, hmap] using hb'
    have h1 (v : Lbl (3 * t)) (hv : v ≠ lu) : (e v).val ≠ 1 := by
      intro h
      exact hv (e.injective (Fin.ext h))
    exact D.ucond _ hback (e lu) (mem_map_of_mem _ hu) rfl (e x) (mem_map_of_mem _ hx)
      (e y) (mem_map_of_mem _ hy) (e.injective.ne hxy) (h1 x hx') (h1 y hy')
  have hU : C.filter IsU = C.filter (fun b => key2 b = ku) := by
    ext b; simp only [mem_filter, and_congr_right_iff]; intro hb
    refine ⟨key_U, fun h => ?_⟩
    rcases hkind b hb with h' | h' | h'
    · exact h'
    · exact (ku_ne_kd (h.symm.trans (key_D h'))).elim
    · exact (ku_ne_kg (h.symm.trans (key_G h'))).elim
  have hD : C.filter IsDiag = C.filter (fun b => key2 b = kd) := by
    ext b; simp only [mem_filter, and_congr_right_iff]; intro hb
    refine ⟨key_D, fun h => ?_⟩
    rcases hkind b hb with h' | h' | h'
    · exact (ku_ne_kd ((key_U h').symm.trans h)).elim
    · exact h'
    · exact (kd_ne_kg (h.symm.trans (key_G h'))).elim
  have cU := (hcount ku).trans (want2 t).1
  have cD := (hcount kd).trans (want2 t).2.1
  have cG := (hcount kg).trans (want2 t).2.2
  refine ⟨C, ?_, hkind, ?_, ?_, ?_⟩
  · intro b hb b' hb' hbb'
    rw [card_le_one]
    intro x hx y hy
    by_contra hxy
    obtain ⟨c, -, hc⟩ := hC.2 x y ((hC.1 b hb).2 _ (mem_inter.1 hx).1 _ (mem_inter.1 hy).1 hxy)
    exact hbb' ((hc b ⟨hb, (mem_inter.1 hx).1, (mem_inter.1 hy).1⟩).trans
      (hc b' ⟨hb', (mem_inter.1 hx).2, (mem_inter.1 hy).2⟩).symm)
  · rw [hU]; exact_mod_cast cU
  · rw [hD]; exact_mod_cast cD
  · have hc := card_eq_sum_card_fiberwise (s := C) (f := key2) (t := {ku, kd, kg}) (by
      intro b hb
      rcases hkind b hb with h | h | h
      · simp [key_U h]
      · simp [key_D h]
      · simp [key_G h])
    rw [sum_insert (by simp [ku_ne_kd, ku_ne_kg]), sum_insert (by simp [kd_ne_kg]), sum_singleton] at hc
    have hcZ : (C.card : ℤ) = ((C.filter (fun b => key2 b = ku)).card : ℤ) +
        ((C.filter (fun b => key2 b = kd)).card : ℤ) + ((C.filter (fun b => key2 b = kg)).card : ℤ) := by
      exact_mod_cast (by rw [add_assoc]; exact hc : C.card = _)
    rw [cU, cD, cG] at hcZ
    apply Nat.eq_sub_of_add_eq
    exact_mod_cast (show (C.card : ℤ) + 2 * (t : ℤ) = 24 * (t : ℤ) ^ 2 by linarith only [hcZ])

end Tuza32.Margin
