module
public import EK.Packing
@[expose] public section

open Finset
namespace EK
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)}

/-- Exact realization of a bounded vector, needed to move from a witness to
a winning folded count. -/
theorem Blocks.realize_vector (P : Blocks V r) (z : Fin r → ℕ)
    (hz : ∀ i, z i ≤ (P.B i).card) : ∃ T, count P T = z := by
  choose A ha hc using fun i => exists_subset_card_eq (hz i)
  refine ⟨univ.biUnion A, ?_⟩
  funext i
  have he : univ.biUnion A ∩ P.B i = A i := by
    ext x
    constructor
    · intro hm
      obtain ⟨hu,hx⟩ := mem_inter.mp hm
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      by_cases he : j = i
      · exact he ▸ hj
      exact (disjoint_left.mp (P.sep he) (ha j hj) hx).elim
    · intro hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,ha i hx⟩
  unfold count
  rw [he]
  exact hc i

theorem Valid.wins_of_le (hv : Valid P F) {X T : Finset V} (ht : T ∈ F)
    (h : ∀ i, count P T i ≤ folded P X i) : X ∈ foldedWins P F := by
  classical
  obtain ⟨U,hu⟩ := P.realize_vector (folded P X) (fun i =>
    le_trans (min_le_left _ _) (card_le_card inter_subset_right))
  exact mem_filter.mpr ⟨mem_univ _,U,hv.count_up ht (by rw [hu]; exact h),hu⟩

namespace SliceProof

theorem union_budget {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (a b : ℕ) (h : ∀ i ∈ s, a * (f i).card ≤ b) :
    a * (s.biUnion f).card ≤ s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm (S.card * _)]
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem disjoint_budget {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) (a : ℕ)
    (h : ∀ i ∈ s, a ≤ (f i).card) :
    s.card * a ≤ (s.biUnion f).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd' : Disjoint (f i) (S.biUnion f) := by
      apply disjoint_left.mpr
      intro x hx hxx
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hxx
      exact disjoint_left.mp (hd (show i ≠ j from by rintro rfl; contradiction)) hx hj'
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm (S.card * _),
      card_union_of_disjoint hd']
    exact Nat.add_le_add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Indices at which the witness needs more than one third of a block.
The distinguished coordinate j is counted separately. -/
def support (P : Blocks V r) (j : Fin r) (T : Finset V) :=
  univ.filter fun i => i ≠ j ∧ (P.B i).card < 3 * count P T i

theorem disjoint_support {j : Fin r} {S : Finset V}
    (hs : ∀ i, i ≠ j → (P.B i).card ≤ 3 * count P S i)
    {f : Fin r → Finset V} (hd : Pairwise fun a b => Disjoint (f a) (f b))
    (he : ∀ a, Disjoint S (f a)) :
    Pairwise fun a b => Disjoint (support P j (f a)) (support P j (f b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro i ha hb
  obtain ⟨hij,h₁⟩ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2.2
  have h₃ := hs i hij
  have h₄ : count P (S ∪ f a ∪ f b) i ≤ (P.B i).card := card_le_card inter_subset_right
  rw [count_union (disjoint_union_left.mpr ⟨he b,hd hab⟩),count_union (he a)] at h₄
  omega

theorem heavy_bound (P : Blocks V r) (j : Fin r) {f : Fin r → Finset V}
    (hd : Pairwise fun a b => Disjoint (f a) (f b)) :
    (univ.filter fun a => (P.B j).card < 3 * count P (f a) j).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2
  have h₃ := (mem_filter.mp hc).2
  have h₄ : count P (f a ∪ f b ∪ f c) j ≤ (P.B j).card := card_le_card inter_subset_right
  rw [count_union (disjoint_union_left.mpr ⟨hd hac,hd hbc⟩),count_union (hd hab)] at h₄
  omega

/-- At most one witness is removed per forbidden ordinary index. -/
theorem marked_bound {α β : Type*} [Fintype α] [DecidableEq β]
    (s : α → Finset β) (hd : Pairwise fun a b => Disjoint (s a) (s b))
    (B : Finset β) :
    (univ.filter fun a => (s a ∩ B).Nonempty).card ≤ B.card := by
  let A := univ.filter fun a => (s a ∩ B).Nonempty
  have hp : Pairwise fun a b => Disjoint (s a ∩ B) (s b ∩ B) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  have hu : A.biUnion (fun a => s a ∩ B) ⊆ B := by
    intro i hi
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp ha).2
  have h := disjoint_budget A _ hp 1 (fun a ha => card_pos.mpr (mem_filter.mp ha).2)
  rw [Nat.mul_one] at h
  exact h.trans (card_le_card hu)

/-- At least half the good indices, up to two losses, give surviving witnesses
with at most one large requirement. -/
theorem survivors (P : Blocks V r) (j : Fin r) (G : Finset (Fin r)) (hj : j ∉ G)
    {f : Fin r → Finset V} (hd : Pairwise fun a b => Disjoint (f a) (f b))
    (hp : Pairwise fun a b => Disjoint (support P j (f a)) (support P j (f b))) :
    ∃ A : Finset (Fin r), G.card ≤ 2 * A.card + 2 ∧
      ∀ a ∈ A, 3 * count P (f a) j ≤ (P.B j).card ∧
        support P j (f a) ⊆ G ∧ (support P j (f a)).card ≤ 1 := by
  let s := fun a => support P j (f a)
  let B := univ \ insert j G
  let M := univ.filter fun a => (s a ∩ B).Nonempty
  let H := univ.filter fun a => (P.B j).card < 3 * count P (f a) j
  let C := univ \ (M ∪ H)
  have hgood : ∀ a ∈ C, 3 * count P (f a) j ≤ (P.B j).card ∧ s a ⊆ G := by
    intro a ha
    have h := (mem_sdiff.mp ha).2
    constructor
    · by_contra! ht
      exact h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht⟩))
    intro i hi
    by_contra hi'
    have hb : i ∈ B := mem_sdiff.mpr ⟨mem_univ _,fun h' =>
      (mem_insert.mp h').elim (mem_filter.mp hi).2.1 hi'⟩
    exact h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,mem_inter.mpr ⟨hi,hb⟩⟩))
  let D := C.filter fun a => 2 ≤ (s a).card
  have hu : D.biUnion s ⊆ G := by
    intro i hi
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hi
    exact (hgood _ (mem_filter.mp ha).1).2 h
  have hD := (disjoint_budget D s hp 2 (fun _ ha => (mem_filter.mp ha).2)).trans (card_le_card hu)
  have hM : M.card ≤ B.card := marked_bound s hp B
  have hB : B.card + (insert j G).card = r := by
    simpa using card_sdiff_add_card_eq_card (subset_univ (insert j G))
  rw [card_insert_of_notMem hj] at hB
  have hH : H.card ≤ 2 := heavy_bound P j hd
  have hC : C.card + (M ∪ H).card = r := by
    simpa using card_sdiff_add_card_eq_card (subset_univ (M ∪ H))
  have hA : (C \ D).card + D.card = C.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨C \ D, by have := card_union_le M H; omega, ?_⟩
  intro a ha
  obtain ⟨hc,hn⟩ := mem_sdiff.mp ha
  exact ⟨(hgood _ hc).1,(hgood _ hc).2,Nat.le_of_not_lt (fun h =>
    hn (mem_filter.mpr ⟨hc,h⟩))⟩

/-- A relative multiplier polynomial in n can be absorbed uniformly by the
one-third tail. The cutoff is deliberately coarse. -/
theorem tail_margin (C n : ℕ) (hn : 150 + 30*C ≤ n) :
    (C+1) * n * 3^n ≤ 2^n * 2^(2*n/3) := by
  induction C generalizing n with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul]
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 153
      · have : n = 150 ∨ n = 151 ∨ n = 152 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      obtain ⟨m,hm⟩ : ∃ m, n = m + 3 := ⟨n-3,by omega⟩
      subst n
      have hi := ih m (by omega) (by omega)
      have hp := Nat.mul_le_mul_right (3^m) (show (m+3) * 27 ≤ 32 * m by omega)
      rw [show 2 * (m+3) / 3 = 2*m/3 + 2 by omega,pow_add,pow_add,pow_add]
      calc
        _ = (m+3) * 27 * 3^m := by rw [Nat.mul_assoc _ 27,Nat.mul_comm 27, show (3:ℕ)^3 = 27 by decide]
        _ ≤ 32 * m * 3^m := hp
        _ = 32 * (m*3^m) := Nat.mul_assoc _ _ _
        _ ≤ 32 * (2^m * 2^(2*m/3)) := Nat.mul_le_mul_left _ hi
        _ = _ := by
          rw [Nat.mul_comm 32,show (32:ℕ) = 2^3*2^2 by decide,Nat.mul_mul_mul_comm (2^m) (2^(2*m/3)) (2^3) (2^2)]
  | succ C ih =>
    obtain ⟨m,hm⟩ : ∃ m, n = m + 30 := ⟨n-30,by omega⟩
    subst n
    have h := ih m (by omega)
    have ht := Nat.mul_le_mul (show C+1+1 ≤ 2*(C+1) by omega) (show m+30 ≤ 2*m by omega)
    rw [Nat.mul_mul_mul_comm 2 (C+1) 2 m,Nat.mul_comm (2*2)] at ht
    rw [show 2 * (m+30) / 3 = 2*m/3 + 20 by omega,pow_add,pow_add,pow_add,
      ← Nat.mul_mul_mul_comm (2^m) (2^(2*m/3)) (2^30) (2^20)]
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [Nat.mul_mul_mul_comm ((C+1)*m) (2*2) (3^m) (3^30)]
    exact Nat.mul_le_mul h (by decide)

omit [Fintype V] in
theorem high_tail (B : Finset V) (C : ℕ) (hn : 150 + 30*C ≤ B.card) :
    (C+1) * B.card * (B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)).card ≤
      B.powerset.card := by
  rw [card_powerset]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 2 * B.card / 3))
  rw [Nat.mul_assoc,Nat.mul_comm _ (2^(2 * B.card / 3))]
  exact (Nat.mul_le_mul_left _ (powerset_tail B _)).trans (tail_margin _ _ hn)

omit [Fintype V] in
theorem lift_relative {B U : Finset V} {A T : Finset (Finset V)} {a b : ℕ}
    (hs : B ⊆ U) (h : A ⊆ U.powerset) (hproj : ∀ X ∈ A, X ∩ B ∈ T)
    (hr : a * T.card ≤ b * B.powerset.card) : a * A.card ≤ b * U.powerset.card := by
  have hp : A.image (fun X => X ∩ B) ⊆ T := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact hproj X hx
  have hq : A.image (fun X => X \ B) ⊆ (U \ B).powerset := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (h hx)) (Subset.refl _))
  refine (Nat.mul_le_mul_left _ ((projection_split A B).trans
    (Nat.mul_le_mul (card_le_card hp) (card_le_card hq)))).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ hr).trans ?_
  rw [Nat.mul_assoc,card_powerset,card_powerset,card_powerset,← pow_add,
    Nat.add_comm,card_sdiff_add_card_eq_card hs]

def atypical (P : Blocks V r) (i : Fin r) :=
  univ.filter fun X => 3 * folded P X i < (P.B i).card

theorem atypical_bound (P : Blocks V r) (i : Fin r) (C : ℕ)
    (hr : 150 + 30*C ≤ r) (hl : Large P r) :
    (C+1) * r * (atypical P i).card ≤ 2 * 2^Fintype.card V := by
  let B := P.B i
  let T := B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)
  let U := T ∪ T.image (fun X => B \ X)
  have ht : (C+1) * r * T.card ≤ B.powerset.card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hl i))).trans
      (high_tail B C (hr.trans (hl i)))
  have hu : (C+1) * r * U.card ≤ 2 * B.powerset.card := by
    refine (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))).trans ?_
    rw [Nat.mul_add]; omega
  have h : atypical P i ⊆ (univ : Finset V).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [← card_univ,← card_powerset]
  apply lift_relative (subset_univ B) h _ hu
  intro X hx
  have hh : 3 * min (X ∩ B).card (B.card - (X ∩ B).card) < B.card := (mem_filter.mp hx).2
  by_cases he : 2 * B.card / 3 ≤ (X ∩ B).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,he⟩)
  have hs : X ∩ B ⊆ B := inter_subset_right
  have hm := card_sdiff_add_card_eq_card hs
  exact mem_union_right _ (mem_image.mpr ⟨B \ (X ∩ B),
    mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by omega⟩,Finset.sdiff_sdiff_eq_self hs⟩)

theorem atypical_union (P : Blocks V r) (C : ℕ)
    (hr : 150 + 30*C ≤ r) (hl : Large P r) :
    (C+1) * (univ.biUnion (atypical P)).card ≤ 2 * 2^Fintype.card V := by
  have h := union_budget univ (atypical P) ((C+1)*r) (2 * 2^Fintype.card V)
    (fun i _ => atypical_bound P i C hr hl)
  rw [card_univ,Fintype.card_fin,Nat.mul_comm (C+1) r,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- A good coordinate has a folded upper tail of at least 1/100 at the
residual count. A witness disjoint from S uses no more than that residual. -/
def Good (P : Blocks V r) (S : Finset V) (i : Fin r) : Prop :=
  2^(P.B i).card ≤ 100 * ((P.B i).powerset.filter fun X =>
    (P.B i).card - count P S i ≤ min X.card ((P.B i).card - X.card)).card

noncomputable def losses (P : Blocks V r) (F : Finset (Finset V)) :=
  (univ \ foldedWins P F) \ univ.biUnion (atypical P)

theorem Valid_fails {i : Fin r} {S : Finset V} (hg : Good P S i)
    (hf : ∀ X ∈ losses P F, folded P X i < (P.B i).card - count P S i) :
    100 * ((losses P F).image (fun X => X ∩ P.B i)).card ≤ 99 * 2^(P.B i).card := by
  let B := P.B i
  let A := (losses P F).image (fun X => X ∩ P.B i)
  let T := B.powerset.filter fun X =>
    B.card - count P S i ≤ min X.card (B.card - X.card)
  have hd : Disjoint A T := by
    apply disjoint_left.mpr
    intro Y hy ht
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact (hf X hx).not_ge (mem_filter.mp ht).2
  have hs : A ∪ T ⊆ B.powerset := by
    intro Y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨X,_,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr inter_subset_right
    exact (mem_filter.mp h).1
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,card_powerset] at h
  change 2^B.card ≤ 100 * T.card at hg
  change 100 * A.card ≤ 99 * 2^B.card
  omega

theorem loss_tests (hv : Valid P F) {S : Finset V} {j : Fin r} {G : Finset (Fin r)}
    (hj : j ∉ G) (hg : ∀ i ∈ G, Good P S i)
    (hs : ∀ i, i ≠ j → (P.B i).card ≤ 3 * count P S i)
    (hw : Witness F r S) (hn : (losses P F).Nonempty) :
    ∃ d : ℕ, G.card ≤ 2*d + 2 ∧ 100^d * (losses P F).card ≤ 99^d * 2^Fintype.card V := by
  obtain ⟨f,hf,hd,he⟩ := hw
  have hp := disjoint_support hs hd he
  obtain ⟨A,ha,ht⟩ := survivors P j G hj hd hp
  have hex (a : A) (X : Finset V) (hx : X ∈ losses P F) :
      ∃ i ∈ support P j (f a), folded P X i < (P.B i).card - count P S i := by
    obtain ⟨hl,hn'⟩ := mem_sdiff.mp hx
    by_contra! h
    apply (mem_sdiff.mp hl).2
    apply hv.wins_of_le (hf a)
    intro i
    have hc : (P.B i).card ≤ 3 * folded P X i := by
      by_contra! hu
      exact hn' (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hu⟩⟩)
    by_cases hle : 3 * count P (f a) i ≤ (P.B i).card
    · omega
    have hi : i ≠ j := by
      rintro rfl
      exact hle (ht a a.property).1
    have hx' := h i (mem_filter.mpr ⟨mem_univ _,hi,lt_of_not_ge hle⟩)
    have hu : count P (S ∪ f a) i ≤ (P.B i).card := card_le_card inter_subset_right
    rw [count_union (he a)] at hu
    omega
  obtain ⟨X,hX⟩ := hn
  choose k hk _ using fun a => hex a X hX
  have hinj : Function.Injective k := by
    intro a b hab
    by_contra he'
    have hne : a.val ≠ b.val := fun e => he' (Subtype.ext e)
    exact disjoint_left.mp (hp hne) (hk a) (by rw [hab]; exact hk b)
  have hfail (a : A) : 100 * ((losses P F).image (fun Y => Y ∩ P.B (k a))).card ≤
      99 * 2^(P.B (k a)).card := by
    apply Valid_fails (hg _ ((ht a a.property).2.1 (hk a)))
    intro Y hY
    obtain ⟨i,hi,hi'⟩ := hex a Y hY
    have heq := card_le_one.mp (ht a a.property).2.2 _ (hk a) _ hi
    rw [heq]
    exact hi'
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = A.card by simp)).symm
  refine ⟨A.card,ha,?_⟩
  have h := disjoint_projection 99 100 (U := (univ : Finset V))
    (A := losses P F) (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun a => P.B (k (e a))) (fun _ => subset_univ _)
    (fun _ _ h => P.sep (fun heq => h (e.injective (hinj heq))))
    (fun a => hfail (e a))
  rwa [card_univ] at h

/-- Bernoulli's inequality with the common denominator cleared. -/
theorem geometric (a n : ℕ) : (a+n) * a^n ≤ a * (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a ((a+1)^n)]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc,Nat.mul_right_comm _ (a^n) a,
      Nat.mul_right_comm (a+n) (a^n) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc, Nat.add_mul (a+n) 1, Nat.mul_add (a+n) a 1]
    omega

theorem folded_density (hv : Valid P F) {S : Finset V} {j : Fin r} {G : Finset (Fin r)}
    (hj : j ∉ G) (hg : ∀ i ∈ G, Good P S i)
    (hs : ∀ i, i ≠ j → (P.B i).card ≤ 3 * count P S i)
    (hm : S ∉ F) (L : ℕ) (hG : 396 * L + 2 ≤ G.card)
    (hr : 150 + 120 * L ≤ r) (hl : Large P r) :
    L * (univ \ foldedWins P F).card ≤ 2^Fintype.card V := by
  have h₁ : 2*L * (losses P F).card ≤ 2^Fintype.card V := by
    by_cases hn : (losses P F).Nonempty
    · obtain ⟨d,hd,hh⟩ := loss_tests hv hj hg hs ((hv.all_missing (by omega) hl S).mp hm) hn
      have ha : 2 * L * 99^d ≤ 100^d := by
        refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 99 by decide)
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (show 99 * (2 * L) ≤ 99 + d by omega)).trans
          (geometric 99 d)
      have h := (Nat.mul_le_mul_right (losses P F).card ha).trans hh
      rw [Nat.mul_comm (2*L), Nat.mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  have h₂ : 2*L * (univ.biUnion (atypical P)).card ≤ 2^Fintype.card V := by
    have h := atypical_union P (4*L) (by omega) hl
    rw [Nat.add_mul, Nat.mul_assoc] at h
    rw [Nat.mul_assoc]
    omega
  have ht : univ \ foldedWins P F ⊆ losses P F ∪ univ.biUnion (atypical P) := by
    intro X hx
    by_cases h : X ∈ univ.biUnion (atypical P)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine (Nat.mul_le_mul_left L ((card_le_card ht).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at h₁ h₂
  omega


end SliceProof
end EK

namespace EK.SliceProof
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- One omission remaining after the relative error estimates of Section 2. -/
def Regular (P : Blocks V r) (S : Finset V) (L : ℕ) : Prop :=
  ∃ j, 10*(P.B j).card < 11*r ∧ count P S j ≤ 1 ∧
    (∀ i, i ≠ j → (P.B i).card ≤ 3*count P S i) ∧
    ∃ G : Finset (Fin r), j ∉ G ∧ (∀ i ∈ G, Good P S i) ∧ 396*L+2 ≤ G.card

open scoped Classical in
def ExceptionalLimit : Prop :=
  ∀ L : ℕ, ∃ R : ℕ, ∀ k ≥ R, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (Q : Blocks X k) (F : Finset (Finset X)), Large Q k → Valid Q F →
    L * ((outside Q F).filter fun s => ¬ Regular Q s.1 L).card ≤ (foldedWins Q F).card

end EK.SliceProof
