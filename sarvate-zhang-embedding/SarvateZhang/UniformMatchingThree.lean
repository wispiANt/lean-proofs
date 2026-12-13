module

public import SarvateZhang.NearMatchingPacking
public import SarvateZhang.NearMatchingException
public import SarvateZhang.ThirdOldPacking
public import SarvateZhang.Transfer
import all SarvateZhang.ReflectionLocalBase
import all SarvateZhang.ThirdOldPacking

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem exists_firstTwoPacking {u j : ℕ} (hu : 5 ≤ u) (hj : j ≤ 2 * u) :
    let n := 6 * (u + j) + 5
    let a := nearMatchingFirstTriples u j
    ∃ (S : Finset ℕ) (P : Blocks (ZMod n)) (F : Fin (3 * u) → Equiv.Perm (ZMod n)),
      S ⊆ Finset.Icc 1 ((n - 1) / 2) ∧ S.card = 3 * a ∧ IsTripleSystem P ∧
      (∀ {x y : ZMod n}, x ≠ y → pairMultiplicity P x y = ∑ d ∈ S, diffCount ((d : ZMod n) + d) x y) ∧
      (∀ i, Function.Involutive (F i)) ∧
      (∀ i x, F i x = x ↔ x = (i.val : ZMod n)) ∧
      (∀ i j x, F i x = F j x → i = j) ∧
      (∀ i x d, F i x ≠ x → d ∈ S →
        F i x - x ≠ (d : ZMod n) + d ∧ F i x - x ≠ -((d : ZMod n) + d)) := by
  dsimp only
  let n := 6 * (u + j) + 5
  let a := nearMatchingFirstTriples u j
  have hn : n % 2 = 1 := by omega
  letI : NeZero n := ⟨by omega⟩
  have hnear := nearMatchingTriples_bounds hu hj
  change a ≤ j ∧ _ at hnear
  have dbl := (zmod_double_bijective (n := n) (by rw [Nat.odd_iff]; exact hn)).1
  by_cases ha : a = 0
  · let f (i : Fin (3*u)) (x : ZMod n) := (i.val : ZMod n) + i.val - x
    have hinv (i : Fin (3*u)) : Function.Involutive (f i) := by intro x; dsimp [f]; abel
    let F (i : Fin (3*u)) := Function.Involutive.toPerm (f i) (hinv i)
    refine ⟨∅, 0, F, Finset.empty_subset _, by simp [ha, a], by simp [IsTripleSystem],
      by simp [pairMultiplicity], hinv, ?_, ?_, by simp⟩
    · intro i x
      change (i.val : ZMod n) + i.val - x = x ↔ _
      constructor
      · intro h
        exact (dbl (by linear_combination h)).symm
      · rintro rfl
        abel
    · intro i j x h
      change f i x = f j x at h
      have hz : (i.val : ZMod n) = (j.val : ZMod n) := dbl (by dsimp [f] at h; linear_combination h)
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : i.val < n),
        Nat.mod_eq_of_lt (by omega : j.val < n)] at hz
  · by_cases he : a = 1 ∧ n = 9 * u - 1
    · obtain ⟨F, hF, hfix, hi, hd⟩ := exists_nearMatchings_exception hu he.2 hn
      have hZ₂ : (2 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by decide : 0 < 2) (by omega : 2 < n)
      have hZ₄ : (4 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by decide : 0 < 4) (by omega : 4 < n)
      have hZ₆ : (6 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by decide : 0 < 6) (by omega : 6 < n)
      have hSum : (2 : ZMod n) + 4 = 6 := by ring
      refine ⟨{1,2,3}, devTriple (2 : ZMod n) 4, F, ?_, ?_,
        isTripleSystem_devTriple hZ₂ hZ₄ (by rw [hSum]; exact hZ₆), ?_, hF, hfix, hi, hd⟩
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · change ({1,2,3} : Finset ℕ).card = 3 * a
        rw [he.1]
        decide
      · intro x y hxy
        rw [pairMultiplicity_devTriple hZ₂ hZ₄ (by rw [hSum]; exact hZ₆) hxy, hSum]
        rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
        norm_num
        rw [add_assoc]
    · obtain ⟨S, hS, hcard, hbound, P, hP, hPc⟩ :=
        exists_scaled_skolemPacking (n := n) (r := a) hn (by omega)
      obtain ⟨F, hF, hfix, hu', hAvoid⟩ := exists_nearMatchings_ordinary (j := j) (m := 3*a+1)
        hu hj (by omega) (Or.inr rfl) he S (fun d hd => ⟨(Finset.mem_Icc.mp (hS hd)).1, hbound d hd⟩)
      exact ⟨S, P, F, hS, hcard, hP, @hPc, hF, hfix, hu', hAvoid⟩

/-- All cyclic bases for the residue-zero matching fill at index three. -/
theorem localMatchingThree_zero_base {u j : ℕ} (hu : 5 ≤ u) (hj : j ≤ 2*u) :
    ∃ B : Blocks (Fin (6 * (u+j) + 5) ⊕ Fin (6 * u)),
      IsLocalFill 3 (fun x y : Fin (6*u) => Shape.matching.mult x.val y.val) B := by
  classical
  let n := 6 * (u + j) + 5
  let s := 6*u
  let a := nearMatchingFirstTriples u j
  let b := nearMatchingThirdTriples u j
  letI : NeZero n := ⟨by omega⟩
  have hn : n % 2 = 1 := by omega
  have hparams := nearMatchingTriples_bounds hu hj
  change a ≤ j ∧ b+1 ≤ u+j ∧ 12*a+6*b = 18*j+12 ∧ (n < 7*u → b+3 ≤ u+j) at hparams
  obtain ⟨S, P, F, hS, hSc, hP, hPc, hF, hFfix, hFuniq, hFavoid⟩ := exists_firstTwoPacking hu hj
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let hub : Fin (s/2) ↪ Fin n := ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  let idx : Fin (s/2) ≃ Fin (3*u) := finCongr (by omega)
  let Fs (i : Fin (s/2)) : Equiv.Perm (Fin n) :=
    (e.trans (F (idx i))).trans e.symm
  have hFs (i : Fin (s/2)) : Function.Involutive (Fs i) := by
    intro x
    simp only [Fs, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hF (idx i) (e x), Equiv.symm_apply_apply]
  have hFsfix (i : Fin (s/2)) (x : Fin n) : Fs i x = x ↔ x = hub i := by
    change e.symm (F (idx i) (e x)) = x ↔ _
    rw [Equiv.symm_apply_eq, hFfix]
    have he : e (hub i) = ((idx i).val : ZMod n) := by
      change ZMod.finEquiv n (hub i) = _
      rw [finEquiv_eq_cast]
      rfl
    rw [← he, Equiv.apply_eq_iff_eq]
  have hFsuniq (i j : Fin (s/2)) (x : Fin n) (hEq : Fs i x = Fs j x) : i = j :=
    idx.injective (hFuniq _ _ (e x) (e.symm.injective hEq))
  let PF := P.map (Finset.map e.symm.toEmbedding)
  have hPF : IsTripleSystem PF := (isTripleSystem_map _ _).mpr hP
  have hPFcount {x y : Fin n} (hxy : x ≠ y) :
      pairMultiplicity PF x y = ∑ d ∈ S, diffCount ((d : ZMod n) + d) (e x) (e y) := by
    have hp := pairMultiplicity_map e.symm.toEmbedding P (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    exact hp.trans (hPc (fun h => hxy (e.injective h)))
  let dblFun : ZMod n →+ ZMod n :=
    { toFun := fun x => x+x
      map_zero' := by simp
      map_add' := fun _ _ => by abel }
  let dbl := AddEquiv.ofBijective dblFun (zmod_double_bijective (by rw [Nat.odd_iff]; exact hn))
  have hDiff (d : ℕ) (x y : ZMod n) :
      diffCount ((d : ZMod n) + d) x y = diffCount (d : ZMod n) (dbl.symm x) (dbl.symm y) := by
    obtain ⟨x, rfl⟩ := dbl.surjective x
    obtain ⟨y, rfl⟩ := dbl.surjective y
    change diffCount (dbl (d : ZMod n)) (dbl x) (dbl y) = _
    simp only [diffCount, ← dbl.map_sub, EmbeddingLike.apply_eq_iff_eq, AddEquiv.symm_apply_apply]
  have hPFpack {x y : Fin n} (hxy : x ≠ y) : pairMultiplicity PF x y ≤ 1 := by
    rw [hPFcount hxy]
    simp only [hDiff]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)).trans
      (by rw [sum_diffCount_odd hn (fun he => hxy (e.injective (dbl.symm.injective he)))])
  have hPFavoid (i : Fin (s/2)) {x y : Fin n} (hxy : x ≠ y) (he : Fs i x = y) :
      pairMultiplicity PF x y = 0 := by
    rw [hPFcount hxy]
    apply Finset.sum_eq_zero
    intro d hd
    have he' : F (idx i) (e x) = e y := by simpa [Fs] using congrArg e he
    have hf := hFavoid (idx i) (e x) d (fun h => hxy (e.injective (h.symm.trans he'))) hd
    rw [he'] at hf
    have hh₁ : (d : ZMod n) + d ≠ e y - e x := Ne.symm hf.1
    have hh₂ : (d : ZMod n) + d ≠ e x - e y := fun h => hf.2 (by rw [h]; abel)
    simp [diffCount, hh₁, hh₂]
  have hPFdeg (x : Fin n) :
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity PF x y) = 6*a := by
    have hf (y : Fin n) : (if x = y then 0 else pairMultiplicity PF x y) =
        ∑ d ∈ S, if x = y then 0 else diffCount ((d : ZMod n) + d) (e x) (e y) := by
      by_cases h : x = y
      · simp [h]
      · simp [h, hPFcount h]
    simp only [hf]
    rw [Finset.sum_comm]
    have hh (d : ℕ) (hd : d ∈ S) :
        (∑ y : Fin n, if x = y then 0 else diffCount ((d : ZMod n) + d) (e x) (e y)) = 2 := by
      simp only [← e.apply_eq_iff_eq (x := x)]
      rw [Equiv.sum_comp e (fun y => if e x = y then 0 else diffCount ((d : ZMod n) + d) (e x) y)]
      have hr := Finset.mem_Icc.mp (hS hd)
      have hd0 : (d : ZMod n) ≠ 0 := zmod_natCast_ne_zero hr.1 (by omega)
      have hdx : (d : ZMod n) + d ≠ 0 := fun h => hd0 (dbl.injective (by simpa [dbl, dblFun] using h))
      exact sum_diffCount_row _ _ hdx
    rw [Finset.sum_const_nat hh, hSc]
    change 3*a*2 = 6*a
    omega
  obtain ⟨R, hR, hRpack, hRdeg⟩ := exists_thirdOldPacking (n := n) (r := u+j) (u := u) (b := b)
    hn (by omega) (by omega) hparams.2.1 hparams.2.2.2 hub
  apply localMatchingThree_of_twoPackings (by omega) hub Fs hFs hFsfix hFsuniq PF R hPF hR
    (fun h => hPFpack h) (fun h => hRpack h) (fun i {_ _} hn he => hPFavoid i hn he)
  intro x
  rw [hPFdeg, hRdeg x]
  have hh := hparams.2.2.1
  dsimp [n, s]
  omega

/-- Uniform index-three matching fills for residue-zero sizes. -/
theorem localMatchingThree_zero {n s : ℕ} (hs : s % 6 = 0) (hs30 : 30 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 5 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill 3 (fun x y : Fin s => Shape.matching.mult x.val y.val) B := by
  obtain ⟨u, rfl⟩ : ∃ u, s = 6*u := ⟨s/6, by omega⟩
  refine transfer_of_bases_six (n₀ := 6*u+5) (by omega) ?_ n hsize (by omega)
  intro j hj
  rw [show 6*u+5+6*j = 6*(u+j)+5 by ring]
  exact localMatchingThree_zero_base (by omega : 5 ≤ u) (by omega : j ≤ 2*u)

#print axioms localMatchingThree_zero

end SarvateZhang
