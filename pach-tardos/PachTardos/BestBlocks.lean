module

public import PachTardos.Symmetry
public import PachTardos.Definitions
public import LST.Shift
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace PT
open Finset
variable {n m t a c : ℕ} {p : Prob n} {I J : Finset (Fin n)} {i j : Fin n}

@[simp] lemma first_mem : i ∈ first n m ↔ i.val < m := by simp [first]

lemma first_card (h : m ≤ n) : (first n m).card = m := by
  rcases h.eq_or_lt with rfl | h
  · have hh : first m m = univ := by ext; simp
    simp [hh]
  · have hh : first n m = Iio (⟨m,h⟩ : Fin n) := by ext; simp [Fin.lt_def]
    rw [hh,Fin.card_Iio]

lemma first_best (hp : Antitone p) (hm : m ≤ n) : best p (first n m) m := by
  refine ⟨first_card hm,?_⟩
  intro i hi j hj
  simp only [first_mem] at hi hj
  exact hp (Fin.le_def.mpr (by omega))

lemma before_first (hb : Height.before I (univ \ I)) : I = first n I.card := by
  have hc := first_card (show I.card ≤ n by simpa using I.card_le_univ)
  by_contra hn
  obtain ⟨i,hi,hn'⟩ := not_subset.mp (show ¬ I ⊆ first n I.card from
    fun hh => hn (eq_of_subset_of_card_le hh hc.le))
  obtain ⟨j,hj,hm⟩ := not_subset.mp (show ¬ first n I.card ⊆ I from
    fun hh => hn (eq_of_subset_of_card_le hh hc.ge).symm)
  have h := hb i hi j (mem_sdiff.mpr ⟨mem_univ _,hm⟩)
  exact hn' (first_mem.mpr (lt_trans (Fin.lt_def.mp h) (first_mem.mp hj)))

lemma cut_cross (hm : I.card = t+a+c) : cross t (cut I a) (cut I c) := by
  intro X hx Y hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  have hs : I ⊆ (X ∩ Y) ∪ ((I \ X) ∪ (I \ Y)) := by
    intro x hh
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have h3 := card_union_le (I \ X) (I \ Y)
  omega

lemma prob_swap (he : p i = p j) (x : Fin n) : p (Equiv.swap i j x) = p x := by
  by_cases hx : x = i
  · simp [hx,he]
  by_cases hy : x = j
  · simp [hy,he]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

lemma best_swap (h : best p I m) (he : p i = p j) : best p (LST.swapPt i j I) m := by
  refine ⟨by rw [LST.swap_card,h.1],?_⟩
  intro x hx y hy
  rw [← prob_swap he y,← prob_swap he x]
  exact h.2 _ (LST.mem_swap.mp hx) _ (mt LST.mem_swap.mpr hy)

lemma swap_mass (he : p i = p j) (I : Finset (Fin n)) (a : ℕ) :
    mass p (cut (LST.swapPt i j I) a) = mass p (cut I a) := by
  have hm (I) (X) (hx : X ∈ cut I a) : LST.swapPt i j X ∈ cut (LST.swapPt i j I) a := by
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold LST.swapPt
    rwa [← map_sdiff,card_map]
  symm
  unfold mass
  refine sum_nbij' (LST.swapPt i j) (LST.swapPt i j) (hm I)
    (fun X hx => by simpa using hm _ _ hx) (fun _ _ => LST.swap_swap)
    (fun _ _ => LST.swap_swap) ?_
  intro X _
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ ?_
  intro x
  simp [prob_swap he]

lemma best_mass (h : best p I m) (h' : best p J m) (a : ℕ) :
    mass p (cut I a) = mass p (cut J a) := by
  suffices aux : ∀ d : ℕ, ∀ I, best p I m → (I \ J).card ≤ d →
      mass p (cut I a) = mass p (cut J a) from aux _ _ h le_rfl
  intro d
  induction d with
  | zero =>
    intro X hx hd
    have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (X \ J).card = 0))
    rw [eq_of_subset_of_card_le hs (by rw [hx.1,h'.1])]
  | succ d ih =>
    intro X hx hd
    by_cases hh : X = J
    · rw [hh]
    obtain ⟨x,hx',hxj⟩ := not_subset.mp (show ¬ X ⊆ J from
      fun hs => hh (eq_of_subset_of_card_le hs (by rw [hx.1,h'.1])))
    obtain ⟨y,hy,hyx⟩ := not_subset.mp (show ¬ J ⊆ X from
      fun hs => hh (eq_of_subset_of_card_le hs (by rw [hx.1,h'.1])).symm)
    have he := le_antisymm (hx.2 _ hx' _ hyx) (h'.2 _ hy _ hxj)
    rw [← swap_mass he X a]
    refine ih _ (best_swap hx he) ?_
    have heq : LST.swapPt y x X \ J = (X \ J).erase x := by
      rw [LST.swap_down hyx hx']
      ext z
      by_cases e : z = y
      · simp [e,hy]
      · simp [e,and_assoc]
    rw [heq,card_erase_of_mem (mem_sdiff.mpr ⟨hx',hxj⟩)]
    omega
end PT
