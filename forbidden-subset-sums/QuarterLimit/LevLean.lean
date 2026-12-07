module

public import QuarterLimit.LevResidue
public import QuarterLimit.EStarQuarterLimitEnd
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.Archimedean
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Lev's growth bound by the fresh-coset argument in the accompanying paper proof.
The quarter-limit pipeline and residue infrastructure are from Zenodo 24368074
(supplement: Anonymous, 2026, CC BY 4.0, with upstream notices retained).
-/

open scoped Pointwise
open EStarBasisFromLev LevResidue

/-- The additive stabilizer, as a finset in the ambient finite group. -/
noncomputable def periodFinset {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) : Finset G := by
  classical
  exact Finset.univ.filter (fun a => a ∈ AddAction.stabilizer G T)

@[simp] private theorem mem_periodFinset {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {T : Finset G} {a : G} : a ∈ periodFinset T ↔ a ∈ AddAction.stabilizer G T := by
  classical
  simp [periodFinset]

/-- Use repeated addition, not the pointwise image under multiplication by j. -/
abbrev repeatedSumset {G : Type*} [AddMonoid G] [DecidableEq G]
    (j : ℕ) (S : Finset G) : Finset G :=
  @SMul.smul ℕ (Finset G) Finset.nsmul j S

/-- Lemma 2: finite two-set Kneser and its repeated-sum consequence. -/
def KneserStatement : Prop :=
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G), X.Nonempty → Y.Nonempty →
      let H := periodFinset (X + Y)
      (X + H).card + (Y + H).card ≤ (X + Y).card + H.card) ∧
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G), S.Nonempty → ∀ j : ℕ, 2 ≤ j →
      let H := periodFinset (repeatedSumset j S)
      j * (S + H).card ≤ (repeatedSumset j S).card + (j - 1) * H.card)

namespace LevLean

/-- List sumset, allowing independent choices in each summand. -/
def listSumset {A : Type*} [DecidableEq A] [AddMonoid A] : List (Finset A) → Finset A
  | [] => {0}
  | U :: Us => U + listSumset Us

private theorem listSumset_nonempty {A : Type*} [DecidableEq A] [AddMonoid A]
    (Us : List (Finset A)) (hne : ∀ U ∈ Us, (U : Finset A).Nonempty) :
    (listSumset Us).Nonempty := by
  induction Us with
  | nil => exact ⟨0, Finset.mem_singleton_self _⟩
  | cons U Us ih =>
    exact (hne U (by simp)).add (ih (fun V hv => hne V (List.mem_cons_of_mem U hv)))

/-- Lemma 3a, with the subtraction moved across the inequality. The ordered
argument applies to both integer sets and the package's natural sets. -/
theorem iterated_cauchy_davenport {A : Type*} [AddMonoid A] [LinearOrder A]
    [IsCancelAdd A] [AddLeftMono A] [AddRightMono A]
    (Us : List (Finset A)) (hne : ∀ U ∈ Us, (U : Finset A).Nonempty) :
    (Us.map Finset.card).sum + 1 ≤ (listSumset Us).card + Us.length := by
  induction Us with
  | nil => simp [listSumset]
  | cons U Us ih =>
    have hU := hne U (by simp)
    have hs := ih (fun V hV => hne V (List.mem_cons_of_mem U hV))
    have htail := listSumset_nonempty Us (fun V hV => hne V (List.mem_cons_of_mem U hV))
    have hc := cauchy_davenport_add_of_linearOrder_isCancelAdd hU htail
    simp only [listSumset, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Lemma 3b: every residue in the next sumset has a new representative. -/
theorem residue_lift (B : Finset ℕ) (L k : ℕ) (hL : 0 < L) (hLB : L ∈ B) :
    residues L (sums B (k + 1) \ sums B k) = residues L (sums B (k + 1)) := by
  classical
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image Finset.sdiff_subset
  · intro c hc
    obtain ⟨a, ha, hac⟩ := Finset.mem_image.mp hc
    let F := (sums B k).filter (fun n : ℕ => (n : ZMod L) = c)
    by_cases hF : F.Nonempty
    · let u := F.max' hF
      obtain ⟨hu, huc⟩ := Finset.mem_filter.mp (F.max'_mem hF)
      have hcast : ((u + L : ℕ) : ZMod L) = c := by
        simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using huc
      have hfresh : u + L ∉ sums B k := by
        intro hm
        have hmax := F.le_max' _ (Finset.mem_filter.mpr ⟨hm, hcast⟩)
        change u + L ≤ u at hmax
        omega
      exact Finset.mem_image.mpr ⟨u + L, Finset.mem_sdiff.mpr
        ⟨Finset.mem_add.mpr ⟨L, hLB, u, hu, add_comm _ _⟩, hfresh⟩, hcast⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr
        ⟨ha, fun hp => hF ⟨a, Finset.mem_filter.mpr ⟨hp, hac⟩⟩⟩, hac⟩

private theorem residues_nsmul (B : Finset ℕ) (L j : ℕ) :
    residues L (sums B j) = repeatedSumset j (residues L B) := by
  induction j with
  | zero =>
    change residues L {0} = {0}
    simp [residues]
  | succ k ih =>
    rw [residues_succ, ih]
    change residues L B + repeatedSumset k (residues L B) =
      repeatedSumset k (residues L B) + residues L B
    exact add_comm _ _

private theorem all_mem_of_residues_subset {L : ℕ} (B : Finset ℕ)
    (hg : B.gcd id = 1) (K : AddSubgroup (ZMod L))
    (hS : ∀ x ∈ residues L B, x ∈ K) (x : ZMod L) : x ∈ K := by
  let K' := K.comap (Int.castAddHom (ZMod L))
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic K'
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have hdvd : d.natAbs ∣ B.gcd id := by
    apply Finset.dvd_gcd
    intro b hb
    have hbK : (b : ℤ) ∈ K' := by
      change (((b : ℤ) : ZMod L)) ∈ K
      simpa using hS (b : ZMod L) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    rw [hd] at hbK
    simpa using (Int.natAbs_dvd_natAbs.mpr (Int.mem_zmultiples_iff.mp hbK))
  have hunit : d.natAbs = 1 := Nat.dvd_one.mp (hg ▸ hdvd)
  have hone : (1 : ℤ) ∈ K' := by
    rw [hd, Int.mem_zmultiples_iff]
    exact Int.natAbs_dvd_natAbs.mp (by simp [hunit])
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective x
  exact (show (v : ℤ) ∈ K' from by simpa using K'.zsmul_mem hone v)

private theorem mem_period_of_add_closed {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} {a : G} (ha : ∀ t ∈ T, a + t ∈ T) :
    a ∈ AddAction.stabilizer G T := by
  apply AddAction.mem_stabilizer_finset'.mpr
  simpa only [vadd_eq_add] using ha

private theorem add_mem_of_period {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} {a t : G} (ha : a ∈ AddAction.stabilizer G T) (ht : t ∈ T) : a + t ∈ T := by
  simpa only [vadd_eq_add] using AddAction.mem_stabilizer_finset'.mp ha ht

/-- A proper sumset has a coset not reached by the previous step, even after
saturating the previous step by the period of the current one. -/
private theorem fresh_coset {L k : ℕ} [NeZero L] (B : Finset ℕ) (hg : B.gcd id = 1)
    (h0 : 0 ∈ B) (hproper : residues L (sums B (k+1)) ≠ Finset.univ) :
    ∃ q ∈ residues L (sums B (k+1)),
      q ∉ residues L (sums B k) + periodFinset (residues L (sums B (k+1))) := by
  classical
  let S := residues L B
  let T := residues L (sums B (k+1))
  let P := residues L (sums B k)
  let H := periodFinset T
  change ∃ q ∈ T, q ∉ P + H
  by_contra! h
  have hstep : S + P = T := (residues_succ B L k).symm
  have hS : ∀ a ∈ S, a ∈ AddAction.stabilizer (ZMod L) T := by
    intro a ha
    apply mem_period_of_add_closed
    intro t ht
    obtain ⟨p, hp, b, hb, rfl⟩ := Finset.mem_add.mp (h t ht)
    rw [show a + (p + b) = b + (a + p) by abel]
    have hap : a + p ∈ T := hstep ▸ Finset.mem_add.mpr ⟨a, ha, p, hp, rfl⟩
    exact add_mem_of_period (mem_periodFinset.mp hb) hap
  have hz : 0 ∈ T := Finset.mem_image.mpr ⟨0, zero_mem_sums B _ h0, by simp⟩
  apply hproper
  apply Finset.eq_univ_of_forall
  intro x
  simpa using add_mem_of_period (all_mem_of_residues_subset B hg _ hS x) hz

private theorem coset_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} {a x : G} : x ∈ ({a} : Finset G) + H ↔ ∃ h ∈ H, a + h = x := by
  simp only [Finset.mem_add, Finset.mem_singleton, exists_eq_left]

/-- Each occupied coset loses at most the total number of holes in S + H. -/
private theorem fiber_bound {L : ℕ} (B : Finset ℕ) (H : Finset (ZMod L))
    (hz : 0 ∈ H) {a : ZMod L} (ha : a ∈ residues L B) :
    (residues L B).card + H.card ≤
      (B.filter (fun b : ℕ => (b : ZMod L) ∈ ({a} : Finset (ZMod L)) + H)).card +
        (residues L B + H).card := by
  classical
  let S := residues L B
  let C := ({a} : Finset (ZMod L)) + H
  let U := B.filter (fun b : ℕ => (b : ZMod L) ∈ C)
  have hC : C ⊆ S + H := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := coset_mem.mp hx
    exact Finset.mem_add.mpr ⟨a, ha, h, hh, rfl⟩
  have hS : S ⊆ S + H := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hz, add_zero _⟩
  have hh : (C \ S).card ≤ ((S + H) \ S).card := Finset.card_le_card (by
    intro x hx
    obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hC hxC, hxS⟩)
  have hi : (C ∩ S).card ≤ U.card := by
    refine (Finset.card_le_card (t := residues L U) ?_).trans Finset.card_image_le
    intro x hx
    obtain ⟨hxC, hxS⟩ := Finset.mem_inter.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxS
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hxC⟩, rfl⟩
  have hc : C.card = H.card := Finset.card_singleton_add a H
  have hsc := Finset.card_inter_add_card_sdiff C S
  have hsat := Finset.card_sdiff_add_card_eq_card hS
  change S.card + H.card ≤ U.card + (S + H).card
  omega

private theorem list_card_bound {A : Type*} (Us : List (Finset A)) (l r : ℕ)
    (h : ∀ U ∈ Us, l ≤ (U : Finset A).card + r) :
    Us.length * l ≤ (Us.map Finset.card).sum + Us.length * r := by
  induction Us with
  | nil => simp
  | cons U Us ih =>
    have hU := h U (by simp)
    have hh := ih (fun V hv => h V (List.mem_cons_of_mem U hv))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Choose an integer fiber for every summand of a representation of q. -/
private theorem lifted_fibers {L : ℕ} (B : Finset ℕ) (K : AddSubgroup (ZMod L))
    (H : Finset (ZMod L)) (hH : ∀ x, x ∈ H ↔ x ∈ K) (j : ℕ) {q : ZMod L}
    (hq : q ∈ residues L (sums B j)) :
    ∃ Us : List (Finset ℕ), Us.length = j ∧
      (∀ U ∈ Us, (U : Finset ℕ).Nonempty ∧
        (residues L B).card + H.card ≤ U.card + (residues L B + H).card) ∧
      listSumset Us ⊆ sums B j ∧
      ∀ x ∈ listSumset Us, (x : ZMod L) ∈ ({q} : Finset (ZMod L)) + H := by
  classical
  have hz : 0 ∈ H := (hH _).mpr K.zero_mem
  induction j generalizing q with
  | zero =>
    have heq : q = 0 := by simpa [sums, residues] using hq
    subst q
    refine ⟨[], rfl, by simp, by simp [listSumset, sums], ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa [listSumset] using hx
    subst x
    exact coset_mem.mpr ⟨0, hz, by simp⟩
  | succ k ih =>
    rw [residues_succ] at hq
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hq
    obtain ⟨Us, hlen, hUs, hsub, hcos⟩ := ih hb
    let U := B.filter (fun x : ℕ => (x : ZMod L) ∈ ({a} : Finset (ZMod L)) + H)
    have hUne : U.Nonempty := by
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, coset_mem.mpr ⟨0, hz, by simpa using hxa.symm⟩⟩⟩
    refine ⟨U :: Us, by simp [hlen], ?_, ?_, ?_⟩
    · intro V hV
      rcases List.mem_cons.mp hV with rfl | hV
      · exact ⟨hUne, fiber_bound B H hz ha⟩
      · exact hUs V hV
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      exact Finset.mem_add.mpr ⟨u, (Finset.mem_filter.mp hu).1, v, hsub hv, rfl⟩
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨d, hd, he⟩ := coset_mem.mp (Finset.mem_filter.mp hu).2
      obtain ⟨e, he', hf⟩ := coset_mem.mp (hcos v hv)
      refine coset_mem.mpr ⟨d + e, (hH _).mpr (K.add_mem ((hH _).mp hd) ((hH _).mp he')), ?_⟩
      rw [Nat.cast_add, ← he, ← hf]
      abel

/-- Lemma 4, in natural-number cardinal arithmetic. -/
theorem growth_step (hK : KneserStatement) (B : Finset ℕ) (L k : ℕ)
    (hL : 0 < L) (hB : B ⊆ Finset.Icc 0 L) (h0 : 0 ∈ B) (hLB : L ∈ B)
    (hg : B.gcd id = 1) (hk : 1 ≤ k) :
    (sums B k).card + min L ((k+1) * (B.card - 2) + 1) ≤ (sums B (k+1)).card := by
  classical
  let _ : NeZero L := ⟨by omega⟩
  let S := residues L B
  let T := residues L (sums B (k+1))
  let P := residues L (sums B k)
  let D := sums B (k+1) \ sums B k
  let H := periodFinset T
  have hz : 0 ∈ S := Finset.mem_image.mpr ⟨0, h0, by simp⟩
  have hScard := residue_card B L hL hB h0 hLB
  change S.card + 1 = B.card at hScard
  have hSpos := Finset.card_pos.mpr (show S.Nonempty from ⟨0, hz⟩)
  have hN : B.card - 2 + 1 = S.card := by omega
  have hmul : (k+1) * (B.card - 2) + (k+1) = (k+1) * S.card := by
    rw [← hN, Nat.mul_add, Nat.mul_one]
  have hsub : sums B k ⊆ sums B (k+1) := fun a ha =>
    Finset.mem_add.mpr ⟨0, h0, a, ha, zero_add a⟩
  have hD : D.card + (sums B k).card = (sums B (k+1)).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hLift : residues L D = T := residue_lift B L k hL hLB
  have hDT : T.card ≤ D.card := by rw [← hLift]; exact Finset.card_image_le
  by_cases hfull : T = Finset.univ
  · have ht : T.card = L := by rw [hfull, Finset.card_univ, ZMod.card]
    omega
  by_cases hlarge : (k+1) * (B.card - 2) + 1 ≤ T.card
  · omega
  obtain ⟨q, hq, hqnew⟩ := fresh_coset B hg h0 hfull
  change q ∉ P + H at hqnew
  let Q := ({q} : Finset (ZMod L)) + H
  have hQ : Q ⊆ T := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := coset_mem.mp hx
    rw [add_comm]
    exact add_mem_of_period (mem_periodFinset.mp hb) hq
  have hQcard : Q.card = H.card := Finset.card_singleton_add q H
  have hQP : ∀ x ∈ Q, x ∉ P := by
    intro x hx hxP
    obtain ⟨b, hb, hbx⟩ := coset_mem.mp hx
    have hneg : -b ∈ H := mem_periodFinset.mpr ((AddAction.stabilizer (ZMod L) T).neg_mem
      (mem_periodFinset.mp hb))
    exact hqnew (Finset.mem_add.mpr ⟨x, hxP, -b, hneg, by rw [← hbx, add_neg_cancel_right]⟩)
  obtain ⟨Us, hlen, hUs, hUsSub, hUsQ⟩ := lifted_fibers B (AddAction.stabilizer (ZMod L) T)
    H (fun _ => mem_periodFinset) (k+1) hq
  have hcd := iterated_cauchy_davenport Us (fun U hU => (hUs U hU).1)
  have hfiber := list_card_bound Us (S.card + H.card) (S + H).card (fun U hU => (hUs U hU).2)
  rw [hlen] at hcd hfiber
  rw [Nat.mul_add] at hfiber
  let inside := D.filter (fun x : ℕ => (x : ZMod L) ∈ Q)
  let outside := D.filter (fun x : ℕ => (x : ZMod L) ∉ Q)
  have hi : (listSumset Us).card ≤ inside.card := Finset.card_le_card (by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hUsSub hx, ?_⟩, hUsQ x hx⟩
    intro hxP
    exact hQP _ (hUsQ x hx) (Finset.mem_image.mpr ⟨x, hxP, rfl⟩))
  have ho : (T \ Q).card ≤ outside.card := by
    refine (Finset.card_le_card (t := residues L outside) ?_).trans Finset.card_image_le
    intro y hy
    obtain ⟨hyT, hyQ⟩ := Finset.mem_sdiff.mp hy
    rw [← hLift] at hyT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hyQ⟩, rfl⟩
  have hsplit : inside.card + outside.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (fun x : ℕ => (x : ZMod L) ∈ Q)
  have hTout := Finset.card_sdiff_add_card_eq_card hQ
  have hkn := hK.2 (ZMod L) S ⟨0, hz⟩ (k+1) (by omega)
  dsimp only at hkn
  have hT : repeatedSumset (k+1) S = T := (residues_nsmul B L (k+1)).symm
  rw [hT, show k + 1 - 1 = k by omega] at hkn
  change (k+1) * (S + H).card ≤ T.card + k * H.card at hkn
  have hkH : (k+1) * H.card = k * H.card + H.card := by rw [Nat.add_mul, Nat.one_mul]
  omega

end LevLean

theorem levGrowthInput_of_kneser (hK : KneserStatement) : LevGrowthInput := by
  intro B L hL hB h0 hLB hg j hj
  cases j with
  | zero => omega
  | succ k =>
    have hn := LevLean.growth_step hK B L k hL hB h0 hLB hg (by omega)
    have hc := residue_card B L hL hB h0 hLB
    have hp : 0 < (residues L B).card := Finset.card_pos.mpr
      ⟨0, Finset.mem_image.mpr ⟨0, h0, by simp⟩⟩
    have hB2 : 2 ≤ B.card := by omega
    rw [show k + 1 - 1 = k by omega]
    exact_mod_cast hn

open Filter Topology in
theorem quarter_limit_filter_of_kneser (hK : KneserStatement) :
    Tendsto (fun n : ℕ => (EStarQuarterLimit.F ⌊(2/3 : ℝ)*n⌋₊ n : ℝ)/(n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | n % 12 = 6}) (𝓝 (1/4 : ℝ)) :=
  EStarQuarterLimit.quarter_limit_filter_relative_to_lev (levGrowthInput_of_kneser hK)

#print axioms levGrowthInput_of_kneser
#print axioms quarter_limit_filter_of_kneser
