module
public import EK.Concentration
public import EK.Tiny
public import EK.Packing
@[expose] public section


open Finset
namespace EK

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {j : Fin r} {A H : Finset (Finset V)}

private theorem total_plus (a b : Fin r → ℕ) :
    total r (fun i => a i + b i) = total r a + total r b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [total]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    omega

private theorem total_at (j : Fin r) (n : ℕ) :
    total r (fun i => if i = j then n else 0) = n := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [total]
    cases j using Fin.cases with
    | zero =>
      simp [total_zero]
    | succ j =>
      simpa [Ne.symm (Fin.succ_ne_zero j)] using ih j

theorem total_budget (S : Finset (Fin r)) (n : ℕ) :
    total r (fun i => if i ∈ S then n else 0) = S.card * n := by
  induction S using Finset.induction_on with
  | empty => simp [total_zero]
  | @insert a S ha ih =>
    have he (i : Fin r) : (if i ∈ insert a S then n else 0) =
        (if i = a then n else 0) + (if i ∈ S then n else 0) := by
      by_cases hi : i = a
      · subst i; simp [ha]
      simp [hi]
    rw [funext he,total_plus,total_at,ih,card_insert_of_notMem ha,Nat.succ_mul,Nat.add_comm n]

/-- Partition part of the coordinate set into d disjoint groups of size m. -/
theorem groups {d m : ℕ} (h : d * m ≤ r) :
    ∃ g : Fin d → Finset (Fin r), (∀ l, (g l).card = m) ∧
      Pairwise (fun l k => Disjoint (g l) (g k)) := by
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin d × Fin m) = d * m by simp)
  let f : Fin d × Fin m ↪ Fin r := e.toEmbedding.trans (Fin.castLEEmb h)
  let g := fun l : Fin d => univ.map (⟨fun i : Fin m => f (l,i),
    fun _ _ he => congrArg Prod.snd (f.injective he)⟩ : Fin m ↪ Fin r)
  refine ⟨g,fun l => by simp [g],?_⟩
  intro l k hk
  apply disjoint_left.mpr
  intro i hl hi
  obtain ⟨a,_,rfl⟩ := mem_map.mp hl
  obtain ⟨b,_,he⟩ := mem_map.mp hi
  exact hk (congrArg Prod.fst (f.injective he.symm))

private theorem retained_disjoint {T U : Finset (Fin r)} (h : Disjoint T U) :
    Disjoint (retained P j (univ \ insert j T)) (retained P j (univ \ insert j U)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := P.cover x
  have aux (W : Finset (Fin r)) (hw : x ∈ retained P j (univ \ insert j W)) : i ∈ W := by
    obtain ⟨he,hout⟩ := mem_sdiff.mp hw
    have hij : i ≠ j := by rintro rfl; exact (mem_sdiff.mp he).2 hi
    by_contra hn
    exact hout (mem_biUnion.mpr ⟨i,by simp [hij,hn],hi⟩)
  exact disjoint_left.mp h (aux T hx) (aux U hy)

/-- A fixed set of exceptional indices with bounded extra budgets.
All remaining coordinates cost at most one on the good event. -/
theorem bounded_groups (hr : 150 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (S : Finset (Fin r)) (D : ℕ)
    (ht : ∀ Y ∈ A, ∀ i ∈ S, (P.B i).card ≤ D * (count P Y i + 1))
    (ho : ∀ Y ∈ A, ∀ i, i ≠ j → i ∉ S → (P.B i).card ≤ 3 * count P Y i)
    {m d : ℕ} (hm : S.card * D < m) (hd : d * m ≤ r) :
    (slice P j).card^d * A.card ≤ (2 * (forced P j H).card)^d * (slice P j).card := by
  obtain ⟨g,hg,hdis⟩ := groups hd
  let T := fun l => univ \ insert j (g l)
  let b := fun l i => (if i ∈ T l then 1 else 0) + (if i ∈ S then D else 0)
  apply disjoint_fiber_bound hr hl ha hs T (fun l => by simp [T])
    (fun _ _ h => retained_disjoint (hdis h)) b
  · intro l
    unfold b
    rw [total_plus,total_budget,total_budget,Nat.mul_one]
    have hle := card_le_card (show T l ⊆ univ \ g l from by
      intro i hi
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hu,fun h => hn (mem_insert_of_mem h)⟩)
    have hc := card_sdiff_add_card_eq_card (subset_univ (g l))
    rw [hg l,card_univ,Fintype.card_fin] at hc
    omega
  intro l Y hy i hi
  by_cases h : i ∈ S
  · have hle := ht Y hy i h
    have hD : D ≤ b l i + 1 := by simp [b,hi,h]; omega
    exact (show 2 * (P.B i).card / 3 ≤ (P.B i).card by omega).trans
      (hle.trans (Nat.mul_le_mul_right _ hD))
  · have hij : i ≠ j := by rintro rfl; simp [T] at hi
    have hle := ho Y hy i hij h
    rw [show b l i = 1 by simp [b,hi,h]]
    omega

private theorem group_decay {m s u a : ℕ} (hm : 0 < m) (hr : 4 * m ≤ r)
    (hs : 0 < s) (hu : 2^(8*m) * (2*u) ≤ s)
    (ha : s^(r/m) * a ≤ (2*u)^(r/m) * s) : 2^(3*r) * a ≤ u := by
  let d := r/m - 1
  have he : r/m = d + 1 := by
    have h := (Nat.le_div_iff_mul_le hm).mpr (show 4 * m ≤ r from hr)
    unfold d
    omega
  have ht : 3*r + 1 ≤ 8*m*d := by
    have hlt : r < (d+2)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    rw [Nat.add_mul,Nat.mul_comm d m] at hlt
    rw [Nat.mul_assoc]
    omega
  have hb := Nat.pow_le_pow_left hu d
  rw [Nat.mul_pow,← pow_mul] at hb
  rw [he,Nat.pow_succ,Nat.pow_succ] at ha
  have h₁ : s^d * a ≤ (2*u)^d * (2*u) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_right_comm (s^d)]
    exact ha
  have h₂ := (Nat.mul_le_mul_right a hb).trans h₁
  rw [Nat.mul_comm (2^(8*m*d)),Nat.mul_assoc] at h₂
  by_cases hz : u = 0
  · rw [hz,Nat.mul_zero] at h₁
    have h₃ := Nat.eq_zero_of_le_zero h₁
    have := (Nat.mul_eq_zero.mp h₃).resolve_left (Nat.pow_pos hs).ne'
    simp [this]
  have h₃ := Nat.le_of_mul_le_mul_left h₂
    (Nat.pow_pos (show 0 < 2*u by omega))
  have h₄ := (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) ht)).trans h₃
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h₄
  omega

/-- Exponentially small relative cardinality for a bounded set of exceptional
coordinates. The cutoff and rarity requirement depend only on the common
budget bound m, independent of the block sizes. -/
theorem bounded_fiber (hr : 150 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (S : Finset (Fin r)) (D : ℕ)
    (ht : ∀ Y ∈ A, ∀ i ∈ S, (P.B i).card ≤ D * (count P Y i + 1))
    (ho : ∀ Y ∈ A, ∀ i, i ≠ j → i ∉ S → (P.B i).card ≤ 3 * count P Y i)
    {m : ℕ} (hm : S.card * D < m) (hrm : 4*m ≤ r)
    (hu : 2^(8*m) * (2*(forced P j H).card) ≤ (slice P j).card) :
    2^(3*r) * A.card ≤ (forced P j H).card := by
  apply group_decay (Nat.zero_lt_of_lt hm) hrm _ hu
  · exact bounded_groups hr hl ha hs S D ht ho hm (Nat.div_mul_le_self r m)
  · exact card_pos.mpr ⟨∅,mem_slice.mpr (by simp)⟩

omit [Fintype V] in
theorem cover_card {I : Type*} [DecidableEq I] (L : Finset I) (f : I → Finset (Finset V))
    {a u : ℕ} (h : ∀ i ∈ L, a * (f i).card ≤ u) :
    a * (L.biUnion f).card ≤ L.card * u := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul L.card,Nat.add_comm (L.card * u)]
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (h i (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

def small (P : Blocks V r) (j : Fin r) (Y : Finset V) :=
  univ.filter fun i => i ≠ j ∧ 3 * count P Y i < (P.B i).card

theorem few_no_tiny (hr : 150 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j) (D : ℕ)
    (ht : ∀ Y ∈ A, ∀ i ∈ small P j Y, (P.B i).card ≤ D * (count P Y i + 1))
    {m : ℕ} (hm : ∀ Y ∈ A, (small P j Y).card * D < m) (hrm : 4*m ≤ r)
    (hu : 2^(8*m) * (2*(forced P j H).card) ≤ (slice P j).card) :
    2^(2*r) * A.card ≤ (forced P j H).card := by
  let f := fun S : Finset (Fin r) => A.filter fun Y => small P j Y = S
  have hc : A ⊆ univ.biUnion f := by
    intro Y hy
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨hy,rfl⟩⟩
  have h (S) (_ : S ∈ univ) : 2^(3*r) * (f S).card ≤ (forced P j H).card := by
    by_cases hne : (f S).Nonempty
    · obtain ⟨Z,hz⟩ := hne
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      have hb := hm Z hz'
      rw [he] at hb
      apply bounded_fiber hr hl ((filter_subset _ _).trans ha) hs S D _ _ hb hrm hu
      · intro Y hy i hi
        obtain ⟨hy',heq⟩ := mem_filter.mp hy
        exact ht Y hy' i (by rw [heq]; exact hi)
      · intro Y hy i hij hi
        by_contra! hn
        apply hi
        rw [← (mem_filter.mp hy).2]
        exact mem_filter.mpr ⟨mem_univ _,hij,hn⟩
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hle := (Nat.mul_le_mul_left _ (card_le_card hc)).trans (cover_card univ f h)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,show 3*r = r + 2*r by omega,
    pow_add,Nat.mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))

/-- Multiplicative gain from a run of consecutive layers of the Boolean cube. -/
theorem layer_gain {a b n y t : ℕ}
    (h : ∀ k, y ≤ k → k < y+t → a * (k+1) ≤ b * (n-k)) :
    a^t * n.choose y ≤ b^t * n.choose (y+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := ih (fun k hk hk' => h k hk (by omega))
    have h₁ := h (y+t) (by omega) (by omega)
    have h₂ : a * n.choose (y+t) ≤ b * n.choose (y+t+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (y+t))
      rw [Nat.mul_assoc,Nat.mul_assoc b,Nat.choose_succ_right_eq,Nat.mul_comm (n.choose _),
        Nat.mul_comm (n.choose _),← Nat.mul_assoc,← Nat.mul_assoc b]
      exact Nat.mul_le_mul_right _ h₁
    rw [pow_succ,pow_succ,Nat.mul_comm (a^t),Nat.mul_assoc, Nat.mul_assoc (b^t)]
    refine (Nat.mul_le_mul_left a he).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h₂

private def shift (b y : ℕ) := if y < 10 then y + b else y + 10*b

private theorem shift_injective (b : ℕ) : Function.Injective (shift b) := by
  intro y z h
  unfold shift at h
  split at h <;> split at h <;> omega

private theorem shift_bound (b y : ℕ) : shift b y < (b+1) * (y+1) := by
  unfold shift
  rw [Nat.succ_mul b,Nat.mul_succ b]
  split
  · omega
  · have := Nat.mul_le_mul_left b (show 10 ≤ y by omega)
    omega

private theorem shift_gain {b n y : ℕ} (hn : 1000 ≤ n) (hb : 1000*b ≤ n)
    (hy : 3*y < n) : 2^(5*b) * n.choose y ≤ n.choose (shift b y) := by
  unfold shift
  split
  · have h := layer_gain (a := 32) (b := 1) (n := n) (y := y) (t := b) (by
      intro k hk hke
      omega)
    rw [Nat.one_pow,Nat.one_mul] at h
    rw [pow_mul]
    exact h
  · have h := layer_gain (a := 3) (b := 2) (n := n) (y := y) (t := 10*b) (by
      intro k hk hke
      omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < 2 by decide) (n := 10*b))
    refine le_trans ?_ h
    rw [← Nat.mul_assoc,← pow_add,show 10*b+5*b = 15*b by omega,pow_mul,pow_mul 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) b)

/-- Codes with c options for each selected coordinate. -/
private theorem layer_codes (S : Finset (Fin r)) (c : ℕ) :
    ∃ e : Fin (c^S.card) → ↥S → Fin c, Function.Injective e := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact ⟨fun _ i => False.elim (notMem_empty _ i.property),
      fun _ _ _ => Subsingleton.elim _ _⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg⟩ := ih
    let f := Fintype.equivFinOfCardEq
      (show Fintype.card (Fin (c^S.card) × Fin c) = c^(insert i S).card by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card_insert_of_notMem hi,pow_succ])
    let enc := fun (z : Fin (c^(insert i S).card)) (x : ↥(insert i S)) =>
      if h : x.val = i then (f.symm z).2 else
        g (f.symm z).1 ⟨x.val,(mem_insert.mp x.property).resolve_left h⟩
    refine ⟨enc,?_⟩
    intro a b h
    apply f.symm.injective
    apply Prod.ext
    · apply hg
      funext x
      have hn : x.val ≠ i := by intro he; exact hi (he ▸ x.property)
      simpa [enc,hn] using congrFun h ⟨x.val,mem_insert_of_mem x.property⟩
    · simpa [enc] using congrFun h ⟨i,mem_insert_self _ _⟩

private theorem block_reassembly (P : Blocks V r) (g : Fin r → Finset V)
    (hg : ∀ i, g i ⊆ P.B i) (i : Fin r) :
    univ.biUnion g ∩ P.B i = g i := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hx⟩ := mem_inter.mp hx
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hu
    by_cases h : k = i
    · exact h ▸ hk
    exact (disjoint_left.mp (P.sep h) (hg k hk) hx).elim
  · intro hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,hg i hx⟩

/-- An injective upward shift of the selected layers amplifies an entire
family. The original count vectors need not agree on the selected blocks. -/
theorem layer_expansion (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (S : Finset (Fin r)) (hj : j ∉ S) (b c : ℕ) (hb : S.card * b < r)
    (v : ℕ → ℕ) (hv : Function.Injective v)
    (hfit : ∀ Y ∈ A, ∀ i ∈ S, v (count P Y i) < (b+1) * (count P Y i + 1))
    (hgain : ∀ Y ∈ A, ∀ i ∈ S, c * (P.B i).card.choose (count P Y i) ≤
      (P.B i).card.choose (v (count P Y i))) :
    c^S.card * A.card ≤ (forced P j H).card := by
  classical
  obtain ⟨enc,henc⟩ := layer_codes S c
  have hh (i : Fin r) (y : ℕ) (h : c * (P.B i).card.choose y ≤
      (P.B i).card.choose (v y)) :
      Nonempty ((Fin c × ↥(powersetCard y (P.B i))) ↪ ↥(powersetCard (v y) (P.B i))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,card_powersetCard,card_powersetCard]
    exact h
  let f := fun i y h => Classical.choice (hh i y h)
  let I := Fin (c^S.card) × ↥A
  let g := fun (z : I) (i : Fin r) =>
    if hi : i ∈ S then
      (f i (count P z.2.val i) (hgain z.2.val z.2.property i hi)
        (enc z.1 ⟨i,hi⟩,⟨z.2.val ∩ P.B i,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩)).val
    else z.2.val ∩ P.B i
  have hg (z : I) (i : Fin r) : g z i ⊆ P.B i := by
    unfold g
    split
    · exact (mem_powersetCard.mp (Subtype.property _)).1
    · exact inter_subset_right
  have hcount (z : I) (i : Fin r) (hi : i ∈ S) :
      (g z i).card = v (count P z.2.val i) := by
    simp only [g,dif_pos hi]
    exact (mem_powersetCard.mp (Subtype.property _)).2
  let X := fun z => univ.biUnion (g z)
  have hX (z : I) (i : Fin r) : X z ∩ P.B i = g z i := block_reassembly P _ (hg z) i
  have hmem (z : I) : X z ∈ forced P j H := by
    have hsl : X z ∈ slice P j := by
      apply mem_slice.mpr
      rw [disjoint_iff_inter_eq_empty,hX]
      simp only [g,dif_neg hj]
      exact disjoint_iff_inter_eq_empty.mp (mem_slice.mp (hs (ha z.2.property)))
    refine mem_forced_of_budget hsl (ha z.2.property) (fun i => if i ∈ S then b else 0) ?_ ?_
    · rwa [total_budget]
    intro i
    rw [show count P (X z) i = (g z i).card from congrArg Finset.card (hX z i)]
    by_cases hi : i ∈ S
    · simp only [if_pos hi,hcount z i hi]
      exact hfit _ z.2.property i hi
    · simp [g,hi,count]
  let lift := fun z : I => (⟨X z,hmem z⟩ : ↥(forced P j H))
  have hin : Function.Injective lift := by
    intro z w he
    have hx : X z = X w := congrArg Subtype.val he
    have hg' (i : Fin r) : g z i = g w i := by rw [← hX,← hX,hx]
    have hsel (i : Fin r) (hi : i ∈ S) :
        enc z.1 ⟨i,hi⟩ = enc w.1 ⟨i,hi⟩ ∧ z.2.val ∩ P.B i = w.2.val ∩ P.B i := by
      have hy := congrArg Finset.card (hg' i)
      rw [hcount z i hi,hcount w i hi] at hy
      have hval := hv hy
      have heq := hg' i
      simp only [g,dif_pos hi] at heq
      have aux (y y' : ℕ) (h₁ : c * (P.B i).card.choose y ≤ (P.B i).card.choose (v y))
          (h₂ : c * (P.B i).card.choose y' ≤ (P.B i).card.choose (v y'))
          (a : Fin c × ↥(powersetCard y (P.B i))) (a' : Fin c × ↥(powersetCard y' (P.B i)))
          (hyy : y = y') (heq' : (f i y h₁ a).val = (f i y' h₂ a').val) :
          a.1 = a'.1 ∧ a.2.val = a'.2.val := by
        subst y'
        have hf := (f i y h₁).injective (Subtype.ext heq' : f i y h₁ a = f i y h₁ a')
        rw [hf]
        exact ⟨rfl,rfl⟩
      exact aux _ _ (hgain _ z.2.property i hi) (hgain _ w.2.property i hi) _ _ hval heq
    apply Prod.ext
    · exact henc (funext fun i => (hsel i.val i.property).1)
    · apply Subtype.ext
      ext x
      obtain ⟨i,hi⟩ := P.cover x
      have hpart : z.2.val ∩ P.B i = w.2.val ∩ P.B i := by
        by_cases h : i ∈ S
        · exact (hsel i h).2
        simpa only [g,dif_neg h] using hg' i
      simpa [hi] using Finset.ext_iff.mp hpart x
  simpa [I,Fintype.card_prod] using Fintype.card_le_of_injective lift hin


theorem many_small_fiber (hr : 1000 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (S : Finset (Fin r)) (hj : j ∉ S) (hk : 1000 ≤ S.card)
    (hy : ∀ Y ∈ A, ∀ i ∈ S, 3 * count P Y i < (P.B i).card) :
    2^(2*r+(r/1000000+4)) * A.card ≤ (forced P j H).card := by
  let b := (r-1)/S.card
  have hk' : S.card < r := by
    have hs' := card_le_card (show insert j S ⊆ (univ : Finset (Fin r)) from subset_univ _)
    rw [card_insert_of_notMem hj,card_univ,Fintype.card_fin] at hs'
    exact hs'
  have hpos : 1 ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < S.card)).mpr (by omega)
  have hb : S.card * b < r := by
    have := Nat.div_mul_le_self (r-1) S.card
    rw [Nat.mul_comm]
    unfold b
    omega
  have hlarge : 2*r+(r/1000000+4) ≤ 5*b*S.card := by
    have hq : r-1 < (b+1)*S.card :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < S.card)).mp (Nat.lt_succ_self b)
    have hm := Nat.mul_le_mul_right S.card hpos
    rw [Nat.succ_mul b] at hq
    rw [Nat.mul_assoc]
    omega
  have hbn : 1000*b ≤ r := (Nat.mul_le_mul_right b hk).trans hb.le
  have h := layer_expansion ha hs S hj b (2^(5*b)) hb (shift b) (shift_injective b)
    (fun _ _ _ _ => shift_bound _ _)
    (fun Y hY i hi => shift_gain (hr.trans (hl i)) (hbn.trans (hl i)) (hy Y hY i hi))
  rw [← pow_mul] at h
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hlarge)).trans h

theorem many_small (hr : 1000 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (hm : ∀ Y ∈ A, 1000 ≤ (small P j Y).card) :
    2^(r+(r/1000000+4)) * A.card ≤ (forced P j H).card := by
  let f := fun S : Finset (Fin r) => A.filter fun Y => small P j Y = S
  have hc : A ⊆ univ.biUnion f := by
    intro Y hy
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨hy,rfl⟩⟩
  have h (S) (_ : S ∈ univ) : 2^(2*r+(r/1000000+4)) * (f S).card ≤ (forced P j H).card := by
    by_cases hne : (f S).Nonempty
    · obtain ⟨Z,hz⟩ := hne
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      have hb := hm Z hz'
      rw [he] at hb
      apply many_small_fiber hr hl ((filter_subset _ _).trans ha) hs S _ hb
      · intro Y hy i hi
        rw [← (mem_filter.mp hy).2] at hi
        exact (mem_filter.mp hi).2.2
      · rw [← he]; simp [small]
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hle := (Nat.mul_le_mul_left _ (card_le_card hc)).trans (cover_card univ f h)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,show 2*r+(r/1000000+4) = r + (r+(r/1000000+4)) by omega,
    pow_add,Nat.mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))


/-- In the first three tenths of a tiny coordinate, compare three consecutive
runs of layers. Their gains are respectively 8, 4 and 2 per step. -/
theorem tiny_layer_gain {n t y : ℕ} (hn : 100*t ≤ n) (hy : 100*y ≤ n) :
    2^(59*t) * n.choose y ≤ n.choose (y + 30*t) := by
  have h₁ := layer_gain (a := 8) (b := 1) (n := n) (y := y) (t := 10*t)
    (by intro k hk he; omega)
  have h₂ := layer_gain (a := 4) (b := 1) (n := n) (y := y+10*t) (t := 9*t)
    (by intro k hk he; omega)
  have h₃ := layer_gain (a := 2) (b := 1) (n := n) (y := y+10*t+9*t) (t := 11*t)
    (by intro k hk he; omega)
  rw [Nat.one_pow,Nat.one_mul] at h₁ h₂ h₃
  rw [show y + 30*t = y+10*t+9*t+11*t by omega,
    show 59*t = 11*t + (2*(9*t)+3*(10*t)) by omega,pow_add,pow_add,
    pow_mul 2 2,pow_mul 2 3,Nat.mul_assoc,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left (2^(11*t)) ((Nat.mul_le_mul_left (4^(9*t)) h₁).trans h₂)).trans h₃

private theorem index_loss (hr : 10000000 ≤ r) : r*r ≤ 2^(r/100000) := by
  have h (m : ℕ) (hm : 100 ≤ m) : (100000*m+100000)*(100000*m+100000) ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      let a := 100000*m+100000
      have hle : 100000*(m+1)+100000 = a + 100000 := by unfold a; omega
      change a*a ≤ 2^m at ih
      have ha : 10000000 ≤ a := (Nat.mul_le_mul_left 100000 hm).trans (Nat.le_add_right _ _)
      have hb := Nat.mul_le_mul_right a ha
      rw [hle,Nat.add_mul a 100000,Nat.mul_add a a 100000,Nat.mul_add 100000 a 100000]
      rw [Nat.mul_comm a 100000]
      have aux (x y z : ℕ) (u : x ≤ y) (v : 10000000*z ≤ x) (w : 10000000 ≤ z) : x + 100000*z + (100000*z + 100000*100000) ≤ y*2 := by
        have hw : 100000*100000 ≤ 100000*z := Nat.mul_le_mul_left _ (le_trans (by decide) w)
        have hv : 100000*z + (100000*z + 100000*z) ≤ x := by
          rw [← Nat.add_mul,← Nat.add_mul]
          exact (Nat.mul_le_mul_right _ (by decide : 300000 ≤ 10000000)).trans v
        rw [Nat.mul_two, Nat.add_assoc]
        exact Nat.add_le_add u (((Nat.add_le_add_left (Nat.add_le_add_left hw _) _).trans hv).trans u)
      exact aux _ _ _ ih hb ha
  have hm : r ≤ 100000*(r/100000)+100000 := by omega
  exact (Nat.mul_le_mul hm hm).trans (h _ (by omega))

/-- A pair of tiny coordinates suffices irrespective of the other blocks. -/
theorem two_tiny (hr : 10000000 ≤ r) (hl : Large P r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (ht : ∀ Y ∈ A, ∃ i k, i ≠ j ∧ k ≠ j ∧ i ≠ k ∧
      100 * count P Y i ≤ (P.B i).card ∧ 100 * count P Y k ≤ (P.B k).card) :
    2^(r+(r/1000000+4)) * A.card ≤ (forced P j H).card := by
  let t := r/100
  let f := fun p : Fin r × Fin r => A.filter fun Y =>
    p.1 ≠ j ∧ p.2 ≠ j ∧ p.1 ≠ p.2 ∧
      100 * count P Y p.1 ≤ (P.B p.1).card ∧ 100 * count P Y p.2 ≤ (P.B p.2).card
  have hc : A ⊆ univ.biUnion f := by
    intro Y hy
    obtain ⟨i,k,h⟩ := ht Y hy
    exact mem_biUnion.mpr ⟨(i,k),mem_univ _,mem_filter.mpr ⟨hy,h⟩⟩
  have h (p) (_ : p ∈ univ) : 2^(r/100000 + (r+(r/1000000+4))) * (f p).card ≤ (forced P j H).card := by
    by_cases hn : (f p).Nonempty
    · obtain ⟨Z,hz⟩ := hn
      obtain ⟨h₁,h₂,h₃,_⟩ := (mem_filter.mp hz).2
      let S := ({p.1,p.2} : Finset (Fin r))
      have he : S.card = 2 := by simp [S,h₃]
      have hS : j ∉ S := by simp [S,Ne.symm h₁,Ne.symm h₂]
      have hb : S.card * (30*t) < r := by rw [he]; unfold t; omega
      have hgain (Y) (hy : Y ∈ f p) (i) (hi : i ∈ S) :
          2^(59*t) * (P.B i).card.choose (count P Y i) ≤
            (P.B i).card.choose (count P Y i + 30*t) := by
        apply tiny_layer_gain ((show 100*t ≤ r by unfold t; omega).trans (hl i))
        obtain ⟨_,_,_,ha',hb'⟩ := (mem_filter.mp hy).2
        simp only [S,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl <;> assumption
      have h₄ := layer_expansion ((filter_subset _ _).trans ha : f p ⊆ H) hs S hS (30*t)
        (2^(59*t)) hb (fun y => y + 30*t) (fun _ _ h => Nat.add_right_cancel h)
        (fun Y _ i _ => by rw [Nat.succ_mul (30*t),Nat.mul_succ (30*t)]; omega) hgain
      rw [he,← pow_mul] at h₄
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show r/100000 + (r+(r/1000000+4)) ≤ 59*t*2 by unfold t; omega))).trans h₄
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have hle := (Nat.mul_le_mul_left _ (card_le_card hc)).trans (cover_card univ f h)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,pow_add,Nat.mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left (hle.trans (Nat.mul_le_mul_right _ (index_loss hr)))
    (Nat.pow_pos (by decide))


/-! Exactly one tiny coordinate. Let its count vary freely while retaining
every other count of a compatible bad base. -/

def cylinder (P : Blocks V r) (j e : Fin r) (A : Finset (Finset V)) :=
  (slice P j).filter fun Z => ∃ Y ∈ A, ∀ i, i ≠ e → count P Z i = count P Y i

def cool (P : Blocks V r) (j : Fin r) := slice P j \ univ.biUnion (highBlocks P j)

def tight (P : Blocks V r) (j e : Fin r) (b : ℕ) :=
  (slice P j).filter fun X => count P X e ≤ b ∧
    ∀ i, i ≠ e → count P X i < 2 * (P.B i).card / 3

def mild (P : Blocks V r) (j e : Fin r) (A : Finset (Finset V)) :=
  ∀ Y ∈ A, (small P j Y).card < 1000 ∧
    ∀ i, i ≠ j → i ≠ e → (P.B i).card ≤ 1000000000 * (count P Y i + 1)

private theorem push_bad {e : Fin r} (ha : A ⊆ H) (hm : mild P j e A)
    {Z X : Finset V} (hz : Z ∈ cylinder P j e A) {b : ℕ} (hsl : X ∈ slice P j)
    (ht : count P X e ≤ b) (K : Finset (Fin r))
    (ho : ∀ i ∈ K, i ≠ e → count P X i < 2 * (P.B i).card / 3) (hb : K.card + b + 1000000000000 ≤ r)
    (hmatch : ∀ i, i ≠ e → i ∉ K → count P X i ≤ count P Z i) :
    X ∈ forced P j H := by
  obtain ⟨Y,hy,hY⟩ := (mem_filter.mp hz).2
  obtain ⟨hs,hD⟩ := hm Y hy
  let a := fun i : Fin r => if i ∈ K then 1 else 0
  let c := fun i : Fin r => if i ∈ small P j Y then 1000000000 else 0
  let t := fun i : Fin r => if i = e then b else 0
  apply mem_forced_of_budget hsl (ha hy) (fun i => (a i + c i) + t i)
  · rw [total_plus,total_plus]
    unfold a c t
    rw [total_at,total_budget,total_budget]
    omega
  intro i
  have hbase : 1 ≤ a i + c i + t i + 1 := Nat.succ_pos _
  have hpos := Nat.mul_le_mul_right (count P Y i+1) hbase
  rw [Nat.one_mul] at hpos
  by_cases he : i = e
  · subst i
    have h := Nat.mul_le_mul_left (a e+c e+t e+1) (Nat.succ_pos (count P Y e))
    rw [Nat.mul_one] at h
    have : t e = b := by simp [t]
    exact lt_of_lt_of_le (by omega) h
  by_cases hi : i ∈ K
  · have hai : a i = 1 := by simp [a,hi]
    have hot := ho i hi he
    by_cases hij : i = j
    · subst i
      have hz' : count P X j = 0 := by simp [count,disjoint_iff_inter_eq_empty.mp (mem_slice.mp hsl)]
      omega
    by_cases hsm : i ∈ small P j Y
    · have hc : c i = 1000000000 := by simp [c,hsm]
      have hl := hD i hij he
      have hb' : 1000000000 ≤ a i + c i + t i + 1 := by omega
      exact lt_of_lt_of_le (by omega) (hl.trans (Nat.mul_le_mul_right _ hb'))
    have hlo : (P.B i).card ≤ 3 * count P Y i := by
      by_contra! hnot
      exact hsm (mem_filter.mpr ⟨mem_univ _,hij,hnot⟩)
    have hb' : 2 ≤ a i + c i + t i + 1 := by omega
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right (count P Y i + 1) hb')
  have hv := hmatch i he hi
  rw [hY i he] at hv
  omega

theorem cool_mass (hr : 150 ≤ r) (hl : Large P r) (j : Fin r) :
    3 * (slice P j).card ≤ 4 * (cool P j).card := by
  have heq := card_sdiff_add_card_inter (slice P j) (univ.biUnion (highBlocks P j))
  have hsmall := highBlocks_union hr hl j
  have hle := card_le_card (inter_subset_right (s₁ := slice P j)
    (s₂ := univ.biUnion (highBlocks P j)))
  unfold cool
  omega

private theorem cool_count {X : Finset V} (hx : X ∈ cool P j) (i : Fin r) :
    count P X i < 2 * (P.B i).card / 3 := by
  by_contra! h
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩)

theorem cylinder_tail {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} {e : Fin r} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (ha : A ⊆ H) (hm : mild P j e A)
    (hn : (P.B e).card ≤ r + r/10000)
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    2^(r/1000) * (cylinder P j e A).card ≤ (slice P j).card := by
  let B := cool P j \ forced P j H
  apply concentration1000 r (by omega) V P j (cylinder P j e A) B
    (filter_subset _ _) (sdiff_subset.trans sdiff_subset)
  · have hc := cool_mass (by omega : 150 ≤ r) hl j
    have hh := card_sdiff_add_card_inter (cool P j) (forced P j H)
    have hi := card_le_card (inter_subset_right (s₁ := cool P j) (s₂ := forced P j H))
    unfold B
    omega
  intro Z hz X hx
  by_contra! h
  obtain ⟨hc,hf⟩ := mem_sdiff.mp hx
  have ht : X ∈ tight P j e (2 * (P.B e).card / 3) :=
    mem_filter.mpr ⟨(mem_sdiff.mp hc).1,(cool_count hc e).le,fun i _ => cool_count hc i⟩
  apply hf
  obtain ⟨hsl,hb,ho⟩ := mem_filter.mp ht
  refine push_bad ha hm hz hsl hb (univ.filter fun i => count P Z i ≠ count P X i)
    (fun i _ => ho i) (by omega) ?_
  intro i _ hi
  by_contra! hlt
  exact hi (mem_filter.mpr ⟨mem_univ _,hlt.ne⟩)

omit [Fintype V] in
private theorem half_mass {B : Finset V} {b : ℕ} (h : B.card = 2*b) :
    2^(2*b) ≤ 2 * (B.powerset.filter fun X => X.card ≤ b).card := by
  let L := B.powerset.filter fun X => X.card ≤ b
  have hu : B.powerset ⊆ L ∪ L.image (fun X => B \ X) := by
    intro X hx
    by_cases hl : X.card ≤ b
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    have hs := mem_powerset.mp hx
    have he := card_sdiff_add_card_eq_card hs
    refine mem_union_right _ (mem_image.mpr ⟨B \ X,
      mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by omega⟩,?_⟩)
    ext x
    have : x ∈ X → x ∈ B := fun hm => hs hm
    simp only [mem_sdiff]
    tauto
  rw [← h,← card_powerset,Nat.two_mul]
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem outside_replace {e i : Fin r} {X Y : Finset V} (h : i ≠ e)
    (hx : X ⊆ P.B e) :
    (X ∪ (Y \ P.B e)) ∩ P.B i = Y ∩ P.B i := by
  ext x
  have he : x ∈ P.B i → x ∉ P.B e := fun hm => disjoint_left.mp (P.sep h) hm
  have hf : x ∈ X → x ∈ P.B e := fun hm => hx hm
  simp only [mem_inter,mem_union,mem_sdiff]
  tauto

private theorem on_replace {e : Fin r} {X Y : Finset V} (hx : X ⊆ P.B e) :
    (X ∪ (Y \ P.B e)) ∩ P.B e = X := by
  rw [union_inter_distrib_right,inter_eq_left.mpr hx,disjoint_iff_inter_eq_empty.mp
    sdiff_disjoint,union_empty]

private theorem tight_mass (hr : 150 ≤ r) (hl : Large P r)
    {e : Fin r} (he : e ≠ j) {b : ℕ} (hb : 2*b ≤ (P.B e).card) :
    2^(2*b) * (slice P j).card ≤ 4 * (tight P j e b).card * 2^(P.B e).card := by
  obtain ⟨B,hB,hsize⟩ := exists_subset_card_eq hb
  let L := B.powerset.filter fun X => X.card ≤ b
  have hx : ∀ X ∈ L, X ⊆ P.B e := fun _ h => (mem_powerset.mp (mem_filter.mp h).1).trans hB
  have hm (X) (hX : X ∈ L) (Y) (hY : Y ∈ cool P j) :
      X ∪ (Y \ P.B e) ∈ tight P j e b := by
    refine mem_filter.mpr ⟨mem_slice.mpr ?_,?_,?_⟩
    · rw [disjoint_iff_inter_eq_empty,outside_replace (Ne.symm he) (hx X hX)]
      exact disjoint_iff_inter_eq_empty.mp (mem_slice.mp (mem_sdiff.mp hY).1)
    · rw [count,on_replace (hx X hX)]
      exact (mem_filter.mp hX).2
    intro i hi
    rw [count,outside_replace hi (hx X hX)]
    exact cool_count hY i
  have hc := replacement_bound (P.B e) hx hm
  have hpart : (cool P j).image (fun Y => Y ∩ P.B e) ⊆ (P.B e).powerset := by
    intro Z hz
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr inter_subset_right
  have hu := card_le_card hpart
  rw [card_powerset] at hu
  have hh : 2^(2*b) ≤ 2 * L.card := half_mass hsize
  have hg : (slice P j).card ≤ 2 * (cool P j).card := by
    have := cool_mass hr hl j
    omega
  refine (Nat.mul_le_mul hh hg).trans ?_
  rw [Nat.mul_mul_mul_comm, Nat.mul_assoc 4]
  exact Nat.mul_le_mul_left 4 (hc.trans (Nat.mul_le_mul_left _ hu))

private theorem tiny_cover {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} {e : Fin r} (he : e ≠ j) (ha : A ⊆ H)
    (hs : H ⊆ slice P j) (hr : 10000000 ≤ r) (hn : (P.B e).card ≤ 2*r)
    (ht : ∀ Y ∈ A, 1000000000 * count P Y e ≤ (P.B e).card) :
    2^(P.B e).card * A.card ≤ (cylinder P j e A).card * 2^(r/100000) := by
  have hm (X) (hx : X ∈ (P.B e).powerset) (Y) (hy : Y ∈ A) :
      X ∪ (Y \ P.B e) ∈ cylinder P j e A := by
    have hX := mem_powerset.mp hx
    refine mem_filter.mpr ⟨mem_slice.mpr ?_,Y,hy,fun i hi => ?_⟩
    · rw [disjoint_iff_inter_eq_empty,outside_replace (Ne.symm he) hX]
      exact disjoint_iff_inter_eq_empty.mp (mem_slice.mp (hs (ha hy)))
    rw [count,outside_replace hi hX]; rfl
  have hc := replacement_bound (P.B e) (fun _ h => mem_powerset.mp h) hm
  rw [card_powerset] at hc
  refine hc.trans (Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (tiny_count _ r hr hn)))
  intro Z hz
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ht Y hy⟩

private def zone (P : Blocks V r) (j e : Fin r) (T : Finset (Fin r)) :=
  (T \ {j,e}).biUnion P.B

private theorem zone_in {i e : Fin r} {T : Finset (Fin r)}
    (hi : i ∈ T) (hij : i ≠ j) (hie : i ≠ e) : P.B i ⊆ zone P j e T :=
  fun _ hx => mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,by simp [hij,hie]⟩,hx⟩

private theorem zone_out {i e : Fin r} {T : Finset (Fin r)}
    (hi : i ∉ T ∨ i = j ∨ i = e) : Disjoint (P.B i) (zone P j e T) := by
  apply disjoint_left.mpr
  intro x hx hw
  obtain ⟨l,hl,hx'⟩ := mem_biUnion.mp hw
  have he : i ≠ l := by
    rintro rfl
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hl
    simp only [mem_insert,mem_singleton] at hn
    tauto
  exact disjoint_left.mp (P.sep he) hx hx'

private theorem zone_disjoint {T U : Finset (Fin r)} {e : Fin r} (h : Disjoint T U) :
    Disjoint (zone P j e T) (zone P j e U) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  have hi' := disjoint_left.mp h (mem_sdiff.mp hi).1
  exact disjoint_left.mp (zone_out (.inl hi')) hxi hy

private theorem zone_subset {e : Fin r} (T : Finset (Fin r)) :
    zone P j e T ⊆ univ \ P.B j :=
  fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp (zone_out (.inr (.inl rfl))) hx⟩

private theorem zone_density {e : Fin r} (ha : A ⊆ H) (hm : mild P j e A)
    (T : Finset (Fin r)) (b : ℕ) (hT : b + 1000000000000 ≤ T.card) :
    (tight P j e b).card *
      ((cylinder P j e A).image (fun Z => Z ∩ zone P j e T)).card ≤
      (forced P j H).card * 2^(zone P j e T).card := by
  let U := zone P j e T
  let C := (cylinder P j e A).image (fun Z => Z ∩ U)
  have hs : ∀ W ∈ C, W ⊆ U := by
    intro W hw
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hw
    exact inter_subset_right
  have hd (W) (hw : W ∈ C) (X) (hx : X ∈ tight P j e b) :
      W ∪ (X \ U) ∈ forced P j H := by
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hsl,ht,ho⟩ := mem_filter.mp hx
    have hoff (i : Fin r) (hi : i ∉ T ∨ i = j ∨ i = e) :
        ((Z ∩ U) ∪ (X \ U)) ∩ P.B i = X ∩ P.B i := by
      have h₁ : Disjoint (P.B i) U := zone_out hi
      ext x
      have h₂ : x ∈ P.B i → x ∉ U := fun h => disjoint_left.mp h₁ h
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    have hsl' : (Z ∩ U) ∪ (X \ U) ∈ slice P j := by
      apply mem_slice.mpr
      rw [disjoint_iff_inter_eq_empty,hoff j (.inr (.inl rfl))]
      exact disjoint_iff_inter_eq_empty.mp (mem_slice.mp hsl)
    have ht' : count P ((Z ∩ U) ∪ (X \ U)) e ≤ b := by
      rw [count,hoff e (.inr (.inr rfl))]
      exact ht
    apply push_bad ha hm hz hsl' ht' (univ \ T)
    · intro i hi hie
      rw [count,hoff i (.inl (mem_sdiff.mp hi).2)]
      exact ho i hie
    · have h := card_sdiff_add_card_eq_card (subset_univ T)
      rw [card_univ,Fintype.card_fin] at h
      omega
    intro i hie hi
    by_cases hij : i = j
    · subst i
      simp [count,disjoint_iff_inter_eq_empty.mp (mem_slice.mp hsl')]
    have hiT : i ∈ T := by simpa using hi
    apply card_le_card
    intro x h
    obtain ⟨hw,hb⟩ := mem_inter.mp h
    have hu : x ∈ U := zone_in hiT hij hie hb
    rcases mem_union.mp hw with h|h
    · exact mem_inter.mpr ⟨(mem_inter.mp h).1,hb⟩
    · exact ((mem_sdiff.mp h).2 hu).elim
  have h := replacement_bound U hs hd
  rw [Nat.mul_comm]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rw [← card_powerset]
  apply card_le_card
  intro Z hz
  obtain ⟨X,_,rfl⟩ := mem_image.mp hz
  exact mem_powerset.mpr inter_subset_right

theorem zone_pair {e : Fin r} (ha : A ⊆ H) (hm : mild P j e A)
    (b : ℕ) (hb : 2 * (b + 1000000000000) ≤ r) :
    (tight P j e b).card^2 * (cylinder P j e A).card ≤
      (forced P j H).card^2 * (slice P j).card := by
  obtain ⟨g,hg,hdis⟩ := groups hb
  have h := disjoint_projection (forced P j H).card (tight P j e b).card
    (U := univ \ P.B j) (A := cylinder P j e A) (filter_subset _ _)
    (fun l => zone P j e (g l)) (fun l => zone_subset (g l))
    (fun _ _ h => zone_disjoint (hdis h)) (fun l => zone_density ha hm (g l) b (hg l).ge)
  simpa only [slice,card_powerset] using h

private theorem combine_decay {s c t u q : ℕ} (hs : 0 < s)
    (ht : s ≤ 2^q * t) (h₁ : 2^(4*q) * c ≤ s) (h₂ : t^2 * c ≤ u^2*s) :
    2^q * c ≤ u := by
  have h₃ : s^2 * c ≤ (2^q)^2 * (u^2*s) := by
    have h := Nat.mul_le_mul_right c (Nat.pow_le_pow_left ht 2)
    rw [Nat.mul_pow,Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left _ h₂)
  have h₄ : s * c ≤ (2^q)^2 * u^2 := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_right_comm s c,← pow_two,Nat.mul_assoc ((2^q)^2)]
    exact h₃
  have h₅ := (Nat.mul_le_mul_right c h₁).trans h₄
  have h₆ : (2^q*c)^2 ≤ u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2) (n := q)) (n := 2))
    rw [Nat.mul_pow,← Nat.mul_assoc,← pow_add,← pow_mul,show q * (2+2) = 4*q by omega,pow_two c,
      ← Nat.mul_assoc]
    exact h₅
  by_contra! h
  have h' := Nat.mul_lt_mul_of_lt_of_lt h h
  rw [pow_two,pow_two] at h₆
  exact h'.not_ge h₆

theorem near_cylinder {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} {e : Fin r} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (ha : A ⊆ H) (hm : mild P j e A) (he : e ≠ j)
    (hn : (P.B e).card ≤ r + r/10000)
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    2^(r/5000) * (cylinder P j e A).card ≤ (forced P j H).card := by
  let b := r/2 - 1000000000000
  have hn' := hl e
  have hsmall := cylinder_tail hr hl ha hm hn hu
  have h₁ := tight_mass (by omega : 150 ≤ r) hl he (b := b) (by unfold b; omega)
  have ht : (slice P j).card ≤ 2^(r/5000) * (tight P j e b).card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := 2*b))
    refine h₁.trans ?_
    rw [Nat.mul_right_comm 4,← Nat.mul_assoc,← pow_add,show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  exact combine_decay (card_pos.mpr ⟨∅,mem_slice.mpr (by simp)⟩) ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4*(r/5000) ≤ r/1000 by omega))).trans hsmall)
    (zone_pair ha hm b (by unfold b; rw [Nat.sub_add_cancel (show 1000000000000 ≤ r / 2 from (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ((by decide : 1000000000000*2 ≤ 1000000000000000000).trans hr))]; exact Nat.mul_div_le r 2))

private theorem med_tiny {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} {e : Fin r} (hr : 1000000000000000000 ≤ r)
    (ha : A ⊆ H) (hs : H ⊆ slice P j) (he : e ≠ j)
    (hn : r + r/10000 ≤ (P.B e).card) (hn' : (P.B e).card ≤ 2*r)
    (ht : ∀ Y ∈ A, 1000000000 * count P Y e ≤ (P.B e).card) :
    2^(r/100000 + (r+(r/1000000+4))) * A.card ≤ (forced P j H).card := by
  let b := (r + r/10000)/2
  obtain ⟨B,hB,hsize⟩ := exists_subset_card_eq
    (show 2*b ≤ (P.B e).card by unfold b;omega)
  let L := B.powerset.filter fun X => X.card ≤ b
  have hrep (X) (hx : X ∈ L) (Y) (hy : Y ∈ A) :
      X ∪ (Y \ P.B e) ∈ forced P j H := by
    have hX := (mem_powerset.mp (mem_filter.mp hx).1).trans hB
    have hm : X ∪ (Y \ P.B e) ∈ slice P j := by
      apply mem_slice.mpr
      rw [disjoint_iff_inter_eq_empty,outside_replace (Ne.symm he) hX]
      exact disjoint_iff_inter_eq_empty.mp (mem_slice.mp (hs (ha hy)))
    apply mem_forced_of_budget hm (ha hy) (fun i => if i = e then b else 0)
    · rw [total_at]; unfold b; omega
    intro i
    by_cases hie : i = e
    · subst i
      rw [count,on_replace hX]
      simp only [if_true]
      have h := (mem_filter.mp hx).2
      rw [Nat.mul_succ]
      omega
    · rw [count,outside_replace hie hX]
      simp [hie,count]
  have hle := replacement_bound (P.B e)
    (fun _ h => (mem_powerset.mp (mem_filter.mp h).1).trans hB) hrep
  have hsmall : (A.image fun Y => Y ∩ P.B e).card ≤ 2^(r/100000) := by
    refine le_trans (card_le_card ?_) (tiny_count (P.B e) r (by omega) hn')
    intro Z hz
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ht Y hy⟩
  have h₁ := hle.trans (Nat.mul_le_mul_left _ hsmall)
  have h₂ := Nat.mul_le_mul_right A.card (half_mass hsize)
  rw [Nat.mul_assoc] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_left 2 h₁)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := r/100000+1))
  rw [← Nat.mul_assoc,← pow_add]
  rw [Nat.mul_comm (forced P j H).card,← Nat.mul_assoc,Nat.mul_comm 2 (2^(r/100000)),← pow_succ] at h₃
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold b;omega))).trans h₃


theorem single_tiny {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} {e : Fin r} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (ha : A ⊆ H) (hs : H ⊆ slice P j) (hm : mild P j e A) (he : e ≠ j)
    (ht : ∀ Y ∈ A, 1000000000 * count P Y e ≤ (P.B e).card)
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    2^(r/100000 + (r+(r/1000000+4))) * A.card ≤ (forced P j H).card := by
  by_cases h : (P.B e).card ≤ 2*r
  · by_cases hn : r + r/10000 ≤ (P.B e).card
    · exact med_tiny hr ha hs he hn h ht
    have h₁ := near_cylinder hr hl ha hm he (by omega) hu
    have h₂ := tiny_cover he ha hs (by omega) h ht
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := r/100000))
    refine le_trans ?_ (Nat.mul_le_mul_right _ h₁)
    have h₃ := Nat.mul_le_mul_left (2^(r/5000)) h₂
    rw [← Nat.mul_assoc,← pow_add,← Nat.mul_assoc] at h₃
    rw [Nat.mul_right_comm,← pow_add]
    have := hl e
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))).trans h₃
  let t := r/50
  have h₁ : ({e} : Finset (Fin r)).card * (30*t) < r := by simp;unfold t;omega
  have hgain (Y) (hY : Y ∈ A) (i) (hi : i ∈ ({e} : Finset (Fin r))) :
      2^(59*t) * (P.B i).card.choose (count P Y i) ≤
        (P.B i).card.choose (count P Y i + 30*t) := by
    obtain rfl := mem_singleton.mp hi
    have := ht Y hY
    exact tiny_layer_gain (by unfold t;omega) (by omega)
  have h₂ := layer_expansion ha hs {e} (by simp [Ne.symm he]) (30*t) (2^(59*t)) h₁
    (fun y => y + 30*t) (fun _ _ h => Nat.add_right_cancel h)
    (fun Y _ i _ => by rw [Nat.succ_mul (30*t),Nat.mul_succ (30*t)];omega) hgain
  rw [card_singleton,pow_one] at h₂
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show r/100000 + (r+(r/1000000+4)) ≤ 59*t by unfold t;omega))).trans h₂

def tiny (P : Blocks V r) (j : Fin r) (Y : Finset V) :=
  univ.filter fun i => i ≠ j ∧ 1000000000 * count P Y i ≤ (P.B i).card

theorem one_tiny {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {A H : Finset (Finset V)} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (hm : ∀ Y ∈ A, (small P j Y).card < 1000 ∧ ∃ e, tiny P j Y = {e})
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    2^(r+(r/1000000+4)) * A.card ≤ (forced P j H).card := by
  let f := fun e => A.filter fun Y => tiny P j Y = {e}
  have hc : A ⊆ univ.biUnion f := by
    intro Y hy
    obtain ⟨e,he⟩ := (hm Y hy).2
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨hy,he⟩⟩
  have h (e) (_ : e ∈ univ) : 2^(r/100000 + (r+(r/1000000+4))) * (f e).card ≤ (forced P j H).card := by
    by_cases hn : (f e).Nonempty
    · have he (Y) (hy : Y ∈ f e) : e ∈ tiny P j Y := by rw [(mem_filter.mp hy).2]; simp
      obtain ⟨Z,hz⟩ := hn
      refine single_tiny hr hl ((filter_subset _ _).trans ha) hs (e := e) ?_
        (mem_filter.mp (he Z hz)).2.1 (fun Y hy => (mem_filter.mp (he Y hy)).2.2) hu
      intro Y hy
      obtain ⟨hy',heq⟩ := mem_filter.mp hy
      refine ⟨(hm Y hy').1,?_⟩
      intro i hij hie
      by_contra! hlt
      have hmem : i ∈ tiny P j Y := mem_filter.mpr ⟨mem_univ _,hij,by omega⟩
      rw [heq] at hmem
      exact hie (mem_singleton.mp hmem)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have hle := (Nat.mul_le_mul_left _ (card_le_card hc)).trans (cover_card univ f h)
  rw [card_univ,Fintype.card_fin,pow_add,Nat.mul_assoc] at hle
  have hidx : r ≤ 2^(r/100000) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans (index_loss (by omega))
  exact Nat.le_of_mul_le_mul_left (hle.trans (Nat.mul_le_mul_right _ hidx)) (Nat.pow_pos (by decide))


/-- Quantitative conclusion of the four covering estimates. The extremely
large constants are chosen only to establish uniform existence. -/
theorem expansion_rate {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {H : Finset (Finset V)} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (hs : H ⊆ slice P j)
    {m : ℕ} (hm : m = 1000000000000)
    (hrare : 2^(8*m) * (2*(forced P j H).card) ≤ (slice P j).card)
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    4 * (2^(r/1000000) * (2^r * H.card)) ≤ (forced P j H).card := by
  classical
  let u := (forced P j H).card
  let A₁ := H.filter fun Y => 1000 ≤ (small P j Y).card
  let A₂ := H.filter fun Y => (small P j Y).card < 1000 ∧ tiny P j Y = ∅
  let A₃ := H.filter fun Y => (small P j Y).card < 1000 ∧ ∃ e, tiny P j Y = {e}
  let A₄ := H.filter fun Y => ∃ i ∈ tiny P j Y, ∃ k ∈ tiny P j Y, i ≠ k
  have h₁ : 2^(r+(r/1000000+4)) * A₁.card ≤ u :=
    many_small (by omega) hl (filter_subset _ _) hs (fun _ hy => (mem_filter.mp hy).2)
  have h₂ : 2^(r+(r/1000000+4)) * A₂.card ≤ u := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show r+(r/1000000+4) ≤ 2*r by omega))).trans ?_
    apply few_no_tiny (by omega) hl (filter_subset _ _) hs 1000000000 _ _
      (by omega : 4*m ≤ r) hrare
    · intro Y hy i hi
      have ht := (mem_filter.mp hy).2.2
      by_contra! h
      have hmem : i ∈ tiny P j Y := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,by omega⟩
      rw [ht] at hmem
      exact notMem_empty _ hmem
    · intro Y hy
      have h := (mem_filter.mp hy).2.1
      omega
  have h₃ : 2^(r+(r/1000000+4)) * A₃.card ≤ u :=
    one_tiny hr hl (filter_subset _ _) hs (fun _ hy => (mem_filter.mp hy).2) hu
  have h₄ : 2^(r+(r/1000000+4)) * A₄.card ≤ u := by
    apply two_tiny (by omega) hl (filter_subset _ _) hs
    intro Y hy
    obtain ⟨i,hi,k,hk,hik⟩ := (mem_filter.mp hy).2
    obtain ⟨hij,h₅⟩ := (mem_filter.mp hi).2
    obtain ⟨hkj,h₆⟩ := (mem_filter.mp hk).2
    exact ⟨i,k,hij,hkj,hik,by omega,by omega⟩
  have hc : H ⊆ (A₁ ∪ A₂) ∪ (A₃ ∪ A₄) := by
    intro Y hy
    by_cases h : 1000 ≤ (small P j Y).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩))
    by_cases hz : tiny P j Y = ∅
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,by omega,hz⟩))
    apply mem_union_right
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hz
    by_cases he : tiny P j Y = {i}
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,by omega,i,he⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hy,i,hi,?_⟩
    by_contra! hn
    apply he
    ext k
    rw [mem_singleton]
    exact ⟨fun hk => (hn k hk).symm,fun hk => hk.symm ▸ hi⟩
  have hsum := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hmul := Nat.mul_le_mul_left (2^(r+(r/1000000+4))) hsum
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at hmul
  have hfinal := hmul.trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (Nat.add_le_add h₃ h₄))
  rw [pow_add,Nat.mul_comm (2^r),Nat.mul_assoc,pow_add,Nat.mul_comm _ (2^4),
    Nat.mul_assoc (2^4),show (2:ℕ)^4 = 16 by decide] at hfinal
  change 4 * (2^(r/1000000) * (2^r * H.card)) ≤ u
  omega

/-- Fixed-factor version used by the saturation endgame. -/
theorem expansion_bound {V : Type} [Fintype V] [DecidableEq V]
    {P : Blocks V r} {H : Finset (Finset V)} (hr : 1000000000000000000 ≤ r)
    (hl : Large P r) (hs : H ⊆ slice P j)
    {m : ℕ} (hm : m = 1000000000000)
    (hrare : 2^(8*m) * (2*(forced P j H).card) ≤ (slice P j).card)
    (hu : 4 * (forced P j H).card ≤ (slice P j).card) :
    4 * (2^r * H.card) ≤ (forced P j H).card := by
  have h := expansion_rate hr hl hs hm hrare hu
  have hle := Nat.le_mul_of_pos_left (2^r * H.card)
    (Nat.pow_pos (by decide : 0 < 2) (n := r/1000000))
  omega

theorem expansion_limit : ExpansionLimit := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = 1000000000000 := ⟨_,rfl⟩
  refine ⟨2^(8*m)*2 + 4,1000000000000000000,?_⟩
  intro k hk X _ _ Q hlarge j _ H hs hrare
  rw [Nat.add_mul,Nat.mul_assoc] at hrare
  exact expansion_bound hk hlarge hs hm (le_trans (Nat.le_add_right _ _) hrare)
    (le_trans (Nat.le_add_left _ _) hrare)

theorem packing_limit : PackingLimit := packing_of_expansion expansion_limit

theorem main_of_slice_limit (h : SliceLimit) : Main := main_of_limits h packing_limit

end EK
