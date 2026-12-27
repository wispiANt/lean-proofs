module

public import PachTardos.Definitions
public import PachTardos.Balance
public import LST.Shift

@[expose] public section

noncomputable section
namespace PT
open Finset Rank
variable {n t : ℕ} {A B : Family n} {p : Prob n} {b : Sizes n}

def odds (p : Prob n) (i : Fin n) := (1-p i)/p i
def scale (p : Prob n) := ∏ i, p i
def omits (A : Family n) : Family n := A.image (fun X => Xᶜ)

lemma mem_omits {E : Finset (Fin n)} : E ∈ omits A ↔ Eᶜ ∈ A := by
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨Eᶜ,h,compl_compl _⟩

@[simp] lemma omits_twice (A : Family n) : omits (omits A) = A := by
  ext X
  simp [mem_omits]

lemma omits_ground (A : Family n) : omits A ⊆ (univ : Finset (Fin n)).powerset :=
  fun _ _ => mem_powerset.mpr (subset_univ _)

lemma union_compl (X Y : Finset (Fin n)) : (Xᶜ ∪ Yᶜ).card + (X ∩ Y).card = n := by
  rw [show Xᶜ ∪ Yᶜ = (X ∩ Y)ᶜ from compl_inf.symm]
  simpa using card_compl_add_card (X ∩ Y)

lemma cross_omits (ht : t ≤ n) :
    cross t A B ↔ admissible (n-t) (omits A) (omits B) := by
  constructor
  · intro h E he F hf
    obtain ⟨X,hx,rfl⟩ := mem_image.mp he
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hf
    have := h X hx Y hy
    have := union_compl X Y
    omega
  · intro h X hx Y hy
    have h0 := h _ (mem_image_of_mem (fun X => Xᶜ) hx) _ (mem_image_of_mem (fun X => Xᶜ) hy)
    have := union_compl X Y
    omega

lemma omits_shift (h : LST.Shifted A) : Height.shifted univ (omits A) := by
  intro E he i hi j _ hij hj
  have hh := h _ (mem_omits.mp he) i j hij (by simp [hi]) (by simp [hj])
  have heq : (insert j (E.erase i))ᶜ = insert i (Eᶜ.erase j) := by
    ext x
    by_cases h1 : x = i
    · simp [h1,hij.ne]
    by_cases h2 : x = j
    · simp [h2,hij.ne']
    simp [h1,h2]
  rwa [mem_omits,heq]

lemma omits_increasing (h : downset (omits A)) : LST.Increasing A := by
  intro X hx Y hxy
  have hm : Xᶜ ∈ omits A := mem_image_of_mem _ hx
  have hh := mem_omits.mp (h _ hm Yᶜ (fun _ h => mem_compl.mpr fun hh => mem_compl.mp h (hxy hh)))
  simpa using hh

lemma odds_unit (hp : capped p) (i : Fin n) : 1 ≤ odds p i := by
  obtain ⟨h1,h2⟩ := hp.2 i
  rw [odds,le_div_iff₀ h1]
  linarith

lemma odds_mono (hp : capped p) {i j} (h : p j ≤ p i) : odds p i ≤ odds p j := by
  rw [odds,odds,div_le_div_iff₀ (hp.2 i).1 (hp.2 j).1]
  linarith

lemma odds_strict (hp : capped p) {i j} (h : p j < p i) : odds p i < odds p j := by
  rw [odds,odds,div_lt_div_iff₀ (hp.2 i).1 (hp.2 j).1]
  linarith

lemma prob_capped (hb : valid b) : capped (prob b) := by
  have hh (i) : (2:ℝ) ≤ b i := by exact_mod_cast hb.2 i
  have hp (i) : 0 < (b i : ℝ) := by linarith [hh i]
  exact ⟨fun i j hij => one_div_le_one_div_of_le (hp i) (by exact_mod_cast hb.1 hij),
    fun i => ⟨one_div_pos.mpr (hp i),one_div_le_one_div_of_le (by norm_num) (hh i)⟩⟩

lemma odds_integral (hb : valid b) (i : Fin n) : odds (prob b) i = ↑(b i - 1) := by
  have h := hb.2 i
  have hh : 0 < (b i : ℝ) := by exact_mod_cast (show 0 < b i by omega)
  rw [odds,prob,Nat.cast_sub (by omega : 1 ≤ b i),Nat.cast_one]
  field_simp

lemma scale_pos (hp : capped p) : 0 < scale p := prod_pos fun i _ => (hp.2 i).1

lemma mass_eq (hp : capped p) (A : Family n) :
    mass p A = scale p * weight (odds p) (omits A) := by
  unfold mass scale weight omits
  rw [sum_image,mul_sum]
  · refine sum_congr rfl fun X _ => ?_
    unfold wt
    rw [← prod_ite_mem_eq Xᶜ (odds p),← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ X
    · simp [h]
    · simp only [h,if_false,mem_compl,not_false_eq_true,if_true,odds]
      have := (hp.2 i).1; field_simp
  · exact fun X _ Y _ h => by simpa using congrArg (fun Z : Finset (Fin n) => Zᶜ) h

lemma mass_pos (hp : capped p) (ha : A.Nonempty) : 0 < mass p A := by
  rw [mass_eq hp]
  obtain ⟨X,hx⟩ := ha
  exact mul_pos (scale_pos hp) (sum_pos
    (fun E _ => wt_pos (I := univ) (fun i _ => odds_unit hp i) (subset_univ E))
    ⟨Xᶜ,mem_image_of_mem _ hx⟩)
end PT

namespace PT
open Finset Rank
variable {n t : ℕ} {A B : Family n} {p : Prob n} {b : Sizes n}

structure Winner (p : Prob n) (t : ℕ) (A B : Family n) : Prop where
  feasible : cross t A B
  maximal : ∀ X Y, cross t X Y → mass p X * mass p Y ≤ mass p A * mass p B

lemma Winner.symm (h : Winner p t A B) : Winner p t B A := by
  refine ⟨LST.Cross.symm h.feasible,?_⟩
  intro X Y hx
  rw [mul_comm,mul_comm (mass p B)]
  exact h.maximal _ _ (LST.Cross.symm hx)

lemma Winner.positive (h : Winner p t A B) (hp : capped p) (ht : t ≤ n) : 0 < mass p A := by
  have hh : cross t ({univ} : Family n) {univ} := by
    intro X hx Y hy
    simpa [mem_singleton.mp hx,mem_singleton.mp hy] using ht
  have hm := mass_pos hp (singleton_nonempty (univ : Finset (Fin n)))
  have hp' := (mul_pos hm hm).trans_le (h.maximal _ _ hh)
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp [mass] at hp'
  · exact mass_pos hp hn

lemma Winner.weight_pos (h : Winner p t A B) (hp : capped p) (ht : t ≤ n) :
    0 < weight (odds p) (omits A) := by
  have hh := h.positive hp ht
  rw [mass_eq hp] at hh
  exact pos_of_mul_pos_right hh (scale_pos hp).le

lemma Winner.best (h : Winner p t A B) (hp : capped p) (ht : t ≤ n) :
    Rank.best (odds p) univ (n-t) (omits A) (omits B) := by
  intro X Y _ _ hh
  have hu : cross t (omits X) (omits Y) := by
    rw [cross_omits ht,omits_twice,omits_twice]
    exact hh
  have hv := h.maximal _ _ hu
  simp only [mass_eq hp,omits_twice] at hv
  apply le_of_mul_le_mul_left _ (pow_pos (scale_pos hp) 2)
  linarith only [hv]

lemma Winner.increasing (h : Winner p t A B) (hp : capped p) (ht : t ≤ n) :
    LST.Increasing A :=
  omits_increasing (Height.downward (fun i _ => odds_unit hp i)
    (omits_ground A) (omits_ground B) (h.best hp ht) ((cross_omits ht).mp h.feasible)
    (h.symm.weight_pos hp ht))

lemma atom_eq (hp : capped p) (X : Finset (Fin n)) :
    (∏ i, if i ∈ X then p i else 1-p i) = scale p * wt (odds p) Xᶜ := by
  simpa [mass,omits,weight] using mass_eq hp ({X} : Family n)

lemma shift_ineq (hp : capped p) {i j : Fin n} (hij : i < j) (A : Family n) :
    mass p A ≤ mass p (LST.shift i j A) ∧
    (mass p A = mass p (LST.shift i j A) → p j = p i ∨ LST.shift i j A = A) := by
  let g (X : Finset (Fin n)) := ∏ i, if i ∈ X then p i else 1-p i
  have hmove (X : Finset (Fin n)) (hx : X ∈ A) (h : LST.route i j A X ≠ X) :
      g X ≤ g (LST.route i j A X) ∧ (p j < p i → g X < g (LST.route i j A X)) := by
    have hn : ¬(i ∈ X ∨ LST.swapPt i j X ∈ A) := fun hh => h (if_pos hh)
    obtain ⟨hi,he⟩ := not_or.mp hn
    have hj : j ∈ X := by
      by_contra hh
      rw [LST.swap_fixed (by simp [hi,hh])] at he
      exact he hx
    have eq : (LST.route i j A X)ᶜ = insert j (Xᶜ.erase i) := by
      rw [LST.route,if_neg hn,LST.swap_down hi hj]
      ext x
      by_cases h1 : x = i
      · simp [h1,hij.ne]
      by_cases h2 : x = j
      · simp [h2,hij.ne']
      simp [h1,h2]
    have hp' := wt_pos (w := odds p) (I := univ) (fun i _ => odds_unit hp i)
      (subset_univ (Xᶜ.erase i))
    have eq' : wt (odds p) Xᶜ = odds p i * wt (odds p) (Xᶜ.erase i) :=
      (mul_prod_erase _ _ (mem_compl.mpr hi)).symm
    have eq'' : wt (odds p) (insert j (Xᶜ.erase i)) = odds p j * wt (odds p) (Xᶜ.erase i) :=
      prod_insert (by simp [hj])
    unfold g
    rw [atom_eq hp,atom_eq hp,eq,eq',eq'']
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (odds_mono hp (hp.1 hij.le)) hp'.le) (scale_pos hp).le,
      fun hl => mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
        (odds_strict hp hl) hp') (scale_pos hp)⟩
  have hl (X) (hx : X ∈ A) : g X ≤ g (LST.route i j A X) := by
    by_cases hn : LST.route i j A X = X
    · rw [hn]
    · exact (hmove X hx hn).1
  unfold mass
  rw [LST.shift_sum]
  refine ⟨sum_le_sum hl,fun hh => ?_⟩
  rcases (hp.1 hij.le).eq_or_lt with he | he
  · exact Or.inl he
  right
  have hr (X) (hx : X ∈ A) : LST.route i j A X = X := by
    by_contra hn
    exact (sum_lt_sum hl ⟨X,hx,(hmove X hx hn).2 he⟩).ne hh
  obtain ⟨hm,_,hs⟩ := LST.route_bij i j A
  ext X
  constructor
  · intro hx
    obtain ⟨Y,hy,rfl⟩ := hs hx
    rwa [hr _ hy]
  · intro hx
    have hmem : LST.route i j A X ∈ LST.shift i j A := hm hx
    rwa [hr _ hx] at hmem
end PT
