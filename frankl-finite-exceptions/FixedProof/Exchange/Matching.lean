module

public import FixedProof.Exchange.ScoreMoments

@[expose] public section

/-! Disjoint matching permutations. The swap formulas below are extracted
unchanged from `Scores/ExG.lean`, with the namespace and local binders adapted. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {ι : Type*} [DecidableEq ι]

/-- the product of the swaps `(i s, j s)`, `s ∈ S`: every `i s` is exchanged with `j s` -/
noncomputable def swp {N : ℕ} (i j : ι → Fin N) (S : Finset ι) : Equiv.Perm (Fin N) := (S.toList.map fun s => Equiv.swap (i s) (j s)).prod

structure Dis {N : ℕ} (i j : ι → Fin N) : Prop where
  ii : Function.Injective i
  jj : Function.Injective j
  ij : ∀ s s', i s ≠ j s'

variable {N : ℕ} {i j : ι → Fin N}

theorem Dis.comm (h : Dis i j) {s s' : ι} (hs : s ≠ s') : Commute (Equiv.swap (i s) (j s)) (Equiv.swap (i s') (j s')) := by
  apply Equiv.Perm.Disjoint.commute
  rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap (h.ij _ _), Equiv.Perm.support_swap (h.ij _ _), disjoint_left]
  intro x hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · exact hs (h.ii hy)
  · exact h.ij _ _ hy
  · exact h.ij _ _ hy.symm
  · exact hs (h.jj hy)

theorem swp_empty : swp i j (∅ : Finset ι) = 1 := by simp [swp]

theorem swp_insert (h : Dis i j) {S : Finset ι} {s : ι} (hs : s ∉ S) : swp i j (insert s S) = Equiv.swap (i s) (j s) * swp i j S := by
  unfold swp
  have p := ((toList_insert hs).map fun s => Equiv.swap (i s) (j s))
  have c : ((insert s S).toList.map fun s => Equiv.swap (i s) (j s)).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (nodup_toList _).imp fun hab => h.comm hab
  rw [p.prod_eq' c, List.map_cons, List.prod_cons]

theorem swp_comm (h : Dis i j) {S : Finset ι} {s : ι} (hs : s ∉ S) : Commute (Equiv.swap (i s) (j s)) (swp i j S) := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; exact Commute.one_right _
  | insert a S ha ih =>
    rw [swp_insert h ha]
    exact (h.comm fun e => hs (by rw [e]; exact mem_insert_self _ _)).mul_right (ih fun e => hs (mem_insert_of_mem e))

theorem swp_sq (h : Dis i j) (S : Finset ι) : swp i j S * swp i j S = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty, one_mul]
  | insert a S ha ih =>
    rw [swp_insert h ha, mul_assoc, ← mul_assoc (swp i j S), ← (swp_comm h ha).eq, mul_assoc, ih, mul_one, Equiv.swap_mul_self]

theorem swp_fix (h : Dis i j) {S : Finset ι} {x : Fin N} (h1 : ∀ s, x ≠ i s) (h2 : ∀ s, x ≠ j s) : swp i j S x = x := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; rfl
  | insert a S ha ih => rw [swp_insert h ha, Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne (h1 a) (h2 a)]

theorem swp_i (h : Dis i j) {S : Finset ι} {s : ι} : swp i j S (i s) = if s ∈ S then j s else i s := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; simp
  | insert a S ha ih =>
    rw [swp_insert h ha, Equiv.Perm.mul_apply, ih]
    by_cases e : s = a
    · subst e; rw [if_neg ha, if_pos (mem_insert_self _ _), Equiv.swap_apply_left]
    · have : (s ∈ insert a S) ↔ s ∈ S := by rw [mem_insert]; tauto
      simp only [this]
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne (h.ij _ _).symm fun q => e (h.jj q)
      · exact Equiv.swap_apply_of_ne_of_ne (fun q => e (h.ii q)) (h.ij _ _)

theorem swp_j (h : Dis i j) {S : Finset ι} {s : ι} : swp i j S (j s) = if s ∈ S then i s else j s := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; simp
  | insert a S ha ih =>
    rw [swp_insert h ha, Equiv.Perm.mul_apply, ih]
    by_cases e : s = a
    · subst e; rw [if_neg ha, if_pos (mem_insert_self _ _), Equiv.swap_apply_right]
    · have : (s ∈ insert a S) ↔ s ∈ S := by rw [mem_insert]; tauto
      simp only [this]
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne (fun q => e (h.ii q)) (h.ij _ _)
      · exact Equiv.swap_apply_of_ne_of_ne (h.ij _ _).symm fun q => e (h.jj q)


theorem Dis.comm_all {N : ℕ} {i j : ι → Fin N} (h : Dis i j) (a b : ι) :
    Commute (Equiv.swap (i a) (j a)) (Equiv.swap (i b) (j b)) := by
  by_cases hab : a = b
  · subst b; exact Commute.refl _
  · exact h.comm hab

theorem swp_as_noncomm {N : ℕ} {i j : ι → Fin N} (h : Dis i j)
    {Ω : Type*} (η : Equiv.Perm (Fin N) →* Equiv.Perm Ω) (S : Finset ι) :
    η (swp i j S) =
      S.noncommProd (fun s => η (Equiv.swap (i s) (j s))) (fun a _ b _ _ => (h.comm_all a b).map η) := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty, map_one]; erw [noncommProd_empty]
  | insert s S hs ih =>
    rw [swp_insert h hs, map_mul, ih]
    erw [noncommProd_insert_of_notMem _ _ _ _ hs]

theorem relabel_dis {N : ℕ} {i j : ι → Fin N} (h : Dis i j) (σ : Equiv.Perm (Fin N)) :
    Dis (σ ∘ i) (σ ∘ j) :=
  ⟨σ.injective.comp h.ii, σ.injective.comp h.jj, fun a b => σ.injective.ne (h.ij a b)⟩

def matchLo (M : ℕ) (s : Fin (M / 2)) : Fin M := ⟨s.val, by omega⟩

def matchHi (M : ℕ) (s : Fin (M / 2)) : Fin M := ⟨M / 2 + s.val, by omega⟩

theorem match_dis (M : ℕ) : Dis (matchLo M) (matchHi M) := by
  constructor
  · intro a b h
    have he := congrArg Fin.val h
    exact Fin.ext he
  · intro a b h
    have he := congrArg Fin.val h
    exact Fin.ext (by simpa [matchHi] using he)
  · intro a b h
    have he := congrArg Fin.val h
    change a.val = M / 2 + b.val at he
    omega

noncomputable def matching (M : ℕ) (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) :
    Equiv.Perm (Fin M) := swp (σ ∘ matchLo M) (σ ∘ matchHi M) S

theorem averaged_matching_energy {M : ℕ} (hM : 1 < M)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (η : Equiv.Perm (Fin M) →* Equiv.Perm Ω)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (g : Ω → ℝ) :
    EE (fun σ : Equiv.Perm (Fin M) => ∑ S : Finset (Fin (M / 2)),
        wt p S * changeSq g (η (matching M σ S))) ≤
      p * M * EE (swapGam η g) := by
  let B := fun x y => changeSq g (η (Equiv.swap x y))
  have diag (x : Fin M) : B x x = 0 := by
    change changeSq g (η (Equiv.swap x x)) = 0
    rw [Equiv.swap_self]
    change changeSq g (η 1) = 0
    simp [changeSq, EE_const]
  have hstep (σ : Equiv.Perm (Fin M)) :
      (∑ S : Finset (Fin (M / 2)), wt p S * changeSq g (η (matching M σ S))) ≤
        p * ∑ s : Fin (M / 2), B (σ (matchLo M s)) (σ (matchHi M s)) := by
    have hd := relabel_dis (match_dis M) σ
    simp_rw [matching, swp_as_noncomm hd η]
    refine weighted_changeSq _ (fun i j => (hd.comm_all i j).map η) (fun i w => ?_) hp hp' g
    change (η _ * η _) w = w
    rw [← map_mul, Equiv.swap_mul_self, map_one]
    rfl
  refine (EE_mono hstep).trans ?_
  rw [EE_mul, EE_sum]
  have e (s : Fin (M / 2)) :
      EE (fun σ : Equiv.Perm (Fin M) => B (σ (matchLo M s)) (σ (matchHi M s))) =
        ((M : ℝ) / (M - 1)) * EE (swapGam η g) := by
    have es := uniform_pair_sum ((match_dis M).ij s s) B diag
    rw [Fintype.card_fin] at es
    have sum : ∑ x, ∑ y, B x y = (M : ℝ)^2 * EE (swapGam η g) := by
      unfold B changeSq swapGam
      simp_rw [← EE_sum]
      rw [← EE_mul]
      congr 1
      funext w
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
      have m0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      field_simp
    rw [sum] at es
    have m1 : (1 : ℝ) < M := by exact_mod_cast hM
    have r : 0 < (M : ℝ) * (M - 1) := by positivity
    apply mul_left_cancel₀ (ne_of_gt r)
    rw [es]
    field_simp
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkm : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ M)]
    exact_mod_cast (show (M / 2 : ℕ) ≤ M - 1 by omega)
  have m1 : (1 : ℝ) < M := by exact_mod_cast hM
  have g0 : 0 ≤ EE (swapGam η g) := EE_nonneg (swapGam_nonneg η g)
  calc
    _ ≤ p * (((M : ℝ) - 1) * (M / (M - 1) * EE (swapGam η g))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkm (by positivity)) hp
    _ = _ := by field_simp

theorem matching_coeff_sq {M : ℕ} (hM : 0 < M) (σ : Equiv.Perm (Fin M))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (c : Fin M → ℝ) :
    (∑ S : Finset (Fin (M / 2)), wt p S * ∑ x, (c (matching M σ S x) - c x)^2) ≤
      8 * p * ∑ x, c x^2 := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let η : Equiv.Perm (Fin M) →* Equiv.Perm (Fin M) := MonoidHom.id _
  let i := fun s => σ (matchLo M s)
  let j := fun s => σ (matchHi M s)
  have hd : Dis i j := relabel_dis (match_dis M) σ
  have e (g : Equiv.Perm (Fin M)) :
      (M : ℝ) * changeSq c g = ∑ x, (c (g x) - c x)^2 := by
    unfold changeSq EE
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have m0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have h := weighted_changeSq (Ω := Fin M) (fun s => Equiv.swap (i s) (j s))
    hd.comm_all (fun s w => Equiv.swap_apply_self (i s) (j s) w) hp hp' c
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M)
  rw [mul_sum, ← mul_assoc, mul_comm (M : ℝ) p, mul_assoc, mul_sum] at h'
  simp_rw [mul_left_comm (M : ℝ), e] at h'
  have hs (S : Finset (Fin (M / 2))) : matching M σ S =
       S.noncommProd (fun s => Equiv.swap (i s) (j s)) (fun a _ b _ _ => hd.comm_all a b) :=
    swp_as_noncomm hd η S
  simp_rw [← hs] at h'
  refine h'.trans ?_
  have hs2 (x y : Fin M) (hne : x ≠ y) :
      (∑ z, (c (Equiv.swap x y z) - c z)^2) = 2 * (c x - c y)^2 := by
    have hx : x ∈ (univ : Finset (Fin M)) := mem_univ _
    have hy : y ∈ (univ : Finset (Fin M)).erase x := mem_erase.2 ⟨hne.symm, mem_univ _⟩
    rw [← sum_erase_add _ _ hx, ← sum_erase_add _ _ hy]
    have z : ∑ z ∈ ((univ : Finset (Fin M)).erase x).erase y, (c (Equiv.swap x y z) - c z)^2 = 0 := by
      apply sum_eq_zero
      intro z hz
      rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.1 (mem_erase.1 hz).2).1 (mem_erase.1 hz).1, sub_self]
      ring
    rw [z, Equiv.swap_apply_right, Equiv.swap_apply_left, zero_add]
    ring
  simp_rw [hs2 _ _ (hd.ij _ _)]
  have bone (x y : Fin M) : 2 * (c x - c y)^2 ≤ 4 * c x ^ 2 + 4 * c y ^ 2 := by
    nlinarith [sq_nonneg (c x + c y)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => bone (i s) (j s)) hp).trans ?_
  have hsum (f : Fin (M / 2) → Fin M) (hf : Function.Injective f) :
      ∑ s, c (f s)^2 ≤ ∑ x, c x^2 := by
    rw [← sum_image (s := univ) (g := f) (f := fun x => c x^2) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, show 8 * p * (∑ x, c x^2) = p * (4 * (∑ x, c x^2) + 4 * (∑ x, c x^2)) by ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hsum i hd.ii) (by norm_num))
      (mul_le_mul_of_nonneg_left (hsum j hd.jj) (by norm_num))) hp

end Exchange
