module

public import RequestProject.Defs

@[expose] public section

/-! Question 2 for two-fold sumsets of four-element subsets. -/
open Finset
open scoped Pointwise

namespace Sumsets.Four

def U (q : ℕ) : ℕ := ((kSubsets q 4).filter fun A => (A + A).card < 10).card


abbrev Quad := ℤ × ℤ × ℤ × ℤ

def points (x : Quad) : Finset ℤ :=
  let (t,a,b,c) := x
  {t, t+a, t+a+b, t+a+b+c}

def hit (x : Quad) : Prop :=
  let (_,a,b,c) := x
  a = b ∨ b = c ∨ a = c ∨ c = a+b ∨ a = b+c

instance (x : Quad) : Decidable (hit x) := by unfold hit; dsimp; infer_instance

private lemma short_iff (l : List ℤ) : l.toFinset.card < l.length ↔ ¬l.Nodup := by
  have h := List.toFinset_card_le (l := l)
  rw [lt_iff_le_and_ne, and_iff_right h]
  exact not_congr (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℤ)))

set_option maxHeartbeats 800000 in
theorem collision (t a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (points (t,a,b,c) + points (t,a,b,c)).card < 10 ↔ hit (t,a,b,c) := by
  let x := t+a
  let y := t+a+b
  let z := t+a+b+c
  let l := [t+t,t+x,t+y,t+z,x+x,x+y,x+z,y+y,y+z,z+z]
  have E : points (t,a,b,c) + points (t,a,b,c) = l.toFinset := by
    ext r
    simp only [points,x,y,z,mem_add, mem_insert, mem_singleton, List.mem_toFinset, l,
      List.mem_cons, List.not_mem_nil, or_false]
    simp only [or_and_right, exists_or, exists_eq_left, add_comm]
    grind (splits := 80)
  rw [E, show 10 = l.length from rfl, short_iff]
  simp only [hit, l, x, y, z, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, List.nodup_nil, or_false, and_true, not_and_or, not_not]
  grind (splits := 80)

def gaps (q : ℕ) : Finset Quad :=
  let s := Icc (1 : ℤ) q
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun (t,a,b,c) => t+a+b+c ≤ q

@[simp] theorem mem_gaps {q : ℕ} {t a b c : ℤ} :
    (t,a,b,c) ∈ gaps q ↔ 0 < t ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ t+a+b+c ≤ q := by
  simp only [gaps, mem_filter, mem_product, mem_Icc]
  omega

private theorem points_inj {q : ℕ} : Set.InjOn points (gaps q : Set Quad) := by
  rintro ⟨t,a,b,c⟩ h ⟨u,d,e,f⟩ k E
  have h₁ := mem_gaps.mp h
  have h₂ := mem_gaps.mp k
  have hh : ∀ r, r ∈ points (t,a,b,c) ↔ r ∈ points (u,d,e,f) := fun r => by rw [E]
  simp only [points, mem_insert, mem_singleton] at hh
  have ht : t = u := by have := hh t; have := hh u; omega
  have ha : a = d := by have := hh (t+a); have := hh (u+d); omega
  have hb : b = e := by have := hh (t+a+b); have := hh (u+d+e); omega
  have hc : c = f := by have := hh (t+a+b+c); have := hh (u+d+e+f); omega
  simp [ht, ha, hb, hc]

private theorem points_image (q : ℕ) : (gaps q).image points = kSubsets q 4 := by
  ext A
  rw [mem_image, kSubsets, mem_powersetCard]
  constructor
  · rintro ⟨⟨t,a,b,c⟩, h, rfl⟩
    rw [mem_gaps] at h
    constructor
    · intro i hi
      simp only [points, mem_insert, mem_singleton] at hi
      rw [mem_Icc]
      omega
    · simp [points, card_insert_of_notMem, show t ≠ t+a by omega,
        show t ≠ t+a+b by omega, show t ≠ t+a+b+c by omega,
        show t+a ≠ t+a+b by omega, show t+a ≠ t+a+b+c by omega,
        show t+a+b ≠ t+a+b+c by omega]
  · rintro ⟨hs, hA⟩
    let v := A.orderEmbOfFin hA
    have h₀ := mem_Icc.mp (hs (A.orderEmbOfFin_mem hA 0))
    have h₃ := mem_Icc.mp (hs (A.orderEmbOfFin_mem hA 3))
    have h₁ : v 0 < v 1 := v.strictMono (by decide)
    have h₂ : v 1 < v 2 := v.strictMono (by decide)
    have h₄ : v 2 < v 3 := v.strictMono (by decide)
    refine ⟨(v 0,v 1-v 0,v 2-v 1,v 3-v 2), mem_gaps.mpr ?_, ?_⟩
    · change 1 ≤ v 0 ∧ _ at h₀
      change _ ∧ v 3 ≤ (q : ℤ) at h₃
      omega
    · have he : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
      have he' : univ.image v = A := A.image_orderEmbOfFin_univ hA
      rw [he] at he'
      simpa [points, add_sub_cancel] using he'

theorem count_gaps (q : ℕ) : U q = ((gaps q).filter hit).card := by
  unfold U
  rw [← points_image, filter_image, card_image_of_injOn (points_inj.mono
    (show (↑(_ : Finset Quad) : Set Quad) ⊆ ↑(gaps q) from filter_subset _ _))]
  congr 1
  apply filter_congr
  rintro ⟨t,a,b,c⟩ h
  obtain ⟨_,ha,hb,hc,_⟩ := mem_gaps.mp h
  exact collision t a b c ha hb hc

end Sumsets.Four
