module

public import StarProof.Sel.Core
public import StarProof.LastStretch.Unshift
public import StarProof.LargeK.Stars

@[expose] public section

open Finset
namespace Sel
open StarProofLargeK UniformCross
open StarProofLastStretch
open Slices
variable {n k t r d m z : ℕ}

/-- `x ↦ z + (n-1-x)`: right-shifted families become left-shifted -/
def emb (n z : ℕ) : Fin n ↪ ℕ := ⟨fun x => z + (n - 1 - x.val), fun x y h => by
  have hx := x.isLt; have hy := y.isLt
  apply Fin.ext; simp only at h; omega⟩

theorem emb_val (x : Fin n) : emb n z x = z + (n - 1 - x.val) := rfl

noncomputable def push (z : ℕ) (G : Family n) : Finset (Finset ℕ) := G.image fun S => S.map (emb n z)

theorem mem_push {G : Family n} {S : PointSet n} : S.map (emb n z) ∈ push z G ↔ S ∈ G :=
  (map_injective (emb n z)).mem_finset_image

theorem card_push (G : Family n) : (push z G).card = G.card :=
  card_image_of_injective _ (map_injective _)

theorem push_ls {G : Family n} (h : Right G) : LS z (push z G) := by
  intro A hA y hy x hx hxy hxA
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  have hbn := b.isLt
  rw [emb_val] at hxy
  let a : Fin n := ⟨n - 1 - (x - z), by omega⟩
  have hax : emb n z a = x := by rw [emb_val]; simp only [a]; omega
  rw [← hax] at hxA ⊢
  have haS : a ∉ S := fun e => hxA (mem_map_of_mem _ e)
  have := h S hS b hb a (Fin.lt_def.mpr (by simp only [a]; omega)) haS
  rw [← map_erase, ← map_insert]
  exact mem_push.mpr this

theorem sys (ht : 2 ≤ t) (hr : 100 * t ≤ r) (hd : 2 ≤ d) (hm : m + t = n) (hz : r * d = z + m + 1)
    (hrd : n ≤ r * d) (hw : 100 * (r * d) ≤ 135 * n) (hw2 : t = 2 ∨ 100 * (r * d) ≤ 130 * n) {G : Fin r → Family n} (hR : ∀ i, Right (G i))
    (hc : ∀ i, ∀ S ∈ G i, S.card = d) (hu : UnionBound m G) :
    Sys univ (fun i => push z (G i)) r d t z m := by
  refine ⟨ht, hr, hd, by simp, hz, by omega, by omega, by omega, fun i _ A hA => ?_, fun i _ => push_ls (hR i), fun X hX => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    refine ⟨fun p hp => ?_, by rw [card_map]; exact hc i S hS⟩
    obtain ⟨b, -, rfl⟩ := mem_map.mp hp
    have := b.isLt
    rw [emb_val, mem_Ico]; omega
  · choose Y hY he using fun i => mem_image.mp (hX i (mem_univ i))
    have : univ.biUnion X = (univ.biUnion Y).map (emb n z) := by
      ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_map, ← he]
      constructor
      · rintro ⟨i, b, hb, e⟩; exact ⟨b, ⟨i, hb⟩, e⟩
      · rintro ⟨b, ⟨i, hb⟩, e⟩; exact ⟨i, b, hb, e⟩
    rw [this, card_map]; exact hu Y hY

theorem arith (ht : 1 ≤ t) (hr : 1 ≤ r) (htk : t ≤ k) (hq : r * k ≤ (r - 1) * n) :
    k < n ∧ n ≤ r * (n - k) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hq
  have h1 : k < n := by
    by_contra h
    have := Nat.mul_le_mul_left q (not_lt.mp h)
    rw [add_mul] at hq; omega
  refine ⟨h1, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rw [add_mul, mul_add] at hq; rw [add_mul]; omega

/-- the theorem in the window `n ≤ r(n-k) ≤ 1.35n`, or `1.3n` if `t ≥ 3`, for `n - k ≥ 2` and `t ≥ 2` -/
theorem near_end (ht : 2 ≤ t) (hr : 100 * t ≤ r) (htk : t ≤ k) (hq : r * k ≤ (r - 1) * n) (hd2 : 2 ≤ n - k)
    (hw : 100 * (r * (n - k)) ≤ 135 * n) (hw2 : t = 2 ∨ 100 * (r * (n - k)) ≤ 130 * n) (F : Fin r → Family n) (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n - t).choose (k - t) ^ r ∧
      (∏ i, (F i).card = (n - t).choose (k - t) ^ r →
        ∃ T : Finset (Fin n), T.card = t ∧ ∀ i, F i = fullStar k T) := by
  obtain ⟨hkn, hrd⟩ := arith (by omega : 1 ≤ t) (by omega) htk hq
  obtain ⟨d, hdn⟩ : ∃ d, n - k = d := ⟨_, rfl⟩
  rw [hdn] at hrd hw hw2 hd2
  obtain ⟨m, hm⟩ : ∃ m, m + t = n := ⟨n - t, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, r * d = z + m + 1 := ⟨r * d - (m + 1), by omega⟩
  let D : Fin r → Family n := fun i => (F i).image compl
  have hDm : ∀ i (X : PointSet n), Xᶜ ∈ D i ↔ X ∈ F i :=
    fun _ _ => compl_injective.mem_finset_image
  have hDc : ∀ i, (D i).card = (F i).card := fun i => card_image_of_injective _ compl_injective
  have hc : ∀ i, ∀ S ∈ D i, S.card = d := fun i S hS => by
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
    rw [card_compl, Fintype.card_fin, hU i X hX, hdn]
  have hu : UnionBound (n - t) D := by
    intro X hX
    choose Y hY he using fun i => mem_image.mp (hX i)
    have h1 := hF Y hY
    have h2 : univ.biUnion X = (univ.filter fun x => ∀ i, x ∈ Y i)ᶜ := by
      ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_compl, mem_filter, ← he, not_forall]
    rw [h2, card_compl, Fintype.card_fin]; omega
  obtain ⟨G, hG, hR⟩ := shift_exists D
  obtain ⟨g1, g2, g3⟩ := keep hG hu hc
  have hS := sys ht hr hd2 hm hz hrd hw hw2 hR g2 (by rwa [show m = n - t by omega])
  obtain ⟨M1, M2⟩ := hS.main
  have hch : m.choose d = (n - t).choose (k - t) := by
    rw [show n - t = m by omega, show d = m - (k - t) by omega]; exact Nat.choose_symm (by omega)
  have hp : ∏ i, (push z (G i)).card = ∏ i, (F i).card :=
    prod_congr rfl fun i _ => by rw [card_push, g3, hDc]
  rw [hp, hch] at M1 M2
  refine ⟨M1, fun e => ?_⟩
  have M3 := M2 e
  let C : PointSet n := univ.filter fun x => x.val < t
  have hC : C.card = t := by
    simp only [C]; rw [Fin.card_filter_val_lt]; omega
  have hGC : ∀ i (S : PointSet n), S.card = d → (S ∈ G i ↔ Disjoint S C) := by
    intro i S hSc
    rw [← mem_push (z := z), M3 i (mem_univ i), mem_powersetCard, card_map, disjoint_left]
    refine ⟨fun h p hp hpC => ?_, fun h => ⟨fun q hq => ?_, hSc⟩⟩
    · have h1 := mem_Ico.mp (h.1 (mem_map_of_mem _ hp))
      have h2 := (mem_filter.mp hpC).2
      rw [emb_val] at h1; omega
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
      have h1 : ¬ p.val < t := fun e => h hp (mem_filter.mpr ⟨mem_univ _, e⟩)
      have := p.isLt
      rw [emb_val, mem_Ico]; omega
  have hdm := hS.dm
  obtain ⟨V, hV, h1⟩ := back hG (by omega) (by omega) (by omega) (by omega) hrd hu hc hC hGC
  refine ⟨V, hV, fun i => ?_⟩
  ext X
  rw [mem_star]
  constructor
  · intro hX
    refine ⟨hU i X hX, ?_⟩
    have h2 := (hDm i X).mpr hX
    have h3 := (h1 i _ (hc i _ h2)).mp h2
    intro p hp
    by_contra hn
    exact disjoint_left.mp h3 (mem_compl.mpr hn) hp
  · rintro ⟨h2, h3⟩
    refine (hDm i X).mp ((h1 i _ (by rw [card_compl, Fintype.card_fin, h2, hdn])).mpr ?_)
    exact disjoint_left.mpr fun p hp hpV => (mem_compl.mp hp) (h3 hpV)

end Sel
