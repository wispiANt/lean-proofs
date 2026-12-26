module

public import CancellableExamples

@[expose] public section

open Finset
namespace CancellableExamples

/-- Realize indexed edges on any sufficiently large finite ground set.
Cancellation on indices also proves the count has no multiplicity. -/
private theorem realize {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    {r n : ℕ} (hn : Fintype.card X ≤ n) (E : I → Finset X)
    (size : ∀ i, (E i).card = r)
    (cancel : ∀ a b c, E a ∪ E b = E a ∪ E c → b = c) :
    ∃ H : Finset (Finset (Fin n)), Valid r H ∧ H.card = Fintype.card I := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin n) by simpa using hn)
  have aux (a b c) (h : (E a).map e ∪ (E b).map e = (E a).map e ∪ (E c).map e) :
      b = c := cancel a b c (map_injective e (by
        rw [map_union, map_union, h]))
  refine ⟨univ.image (fun i => (E i).map e), ⟨?_, ?_⟩, ?_⟩
  · simp [size]
  · intro A hA B hB C hC h
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hB
    obtain ⟨c, _, rfl⟩ := mem_image.mp hC
    rw [aux a b c h]
  · rw [card_image_of_injective, card_univ]
    intro b c h
    exact aux b b c (congrArg ((E b).map e ∪ ·) h)

private abbrev L := Fin 5

-- The omitted labels sum to minus the sum of the triple.
private def score (s : Finset L) : L :=
  if s.card = 3 then -(∑ x ∈ s, x) else ∑ x ∈ s, x

private lemma budget {a b c : Finset L} (h : a ∪ b = a ∪ c) :
    (b \ c).card + (c \ b).card ≤ a.card := by
  rw [← card_union_of_disjoint (show Disjoint (b \ c) (c \ b) by
    simp only [disjoint_left, mem_sdiff]; grind)]
  apply card_le_card
  intro x hx
  have := Finset.ext_iff.mp h x
  simp only [mem_union, mem_sdiff] at *
  tauto

private lemma exchange {a b c : Finset L} (h : a ∪ b = a ∪ c)
    (ha : a.card = 3) (hc : b.card = c.card) (hs : score b = score c) : b = c := by
  have hb := budget h
  have h₁ := card_sdiff_add_card_inter b c
  have h₂ := card_sdiff_add_card_inter c b
  rw [inter_comm] at h₂
  by_cases he : (b \ c).card = 0
  · exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)) hc.ge
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (b \ c).card = 1 by omega)
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (c \ b).card = 1 by omega)
  unfold score at hs
  rw [hc] at hs
  have eq : ∑ i ∈ b, i = ∑ i ∈ c, i := by split at hs <;> simpa using hs
  rw [← sum_inter_add_sum_sdiff b c, ← sum_inter_add_sum_sdiff c b, inter_comm c,
    hx, hy, sum_singleton, sum_singleton, add_right_inj] at eq
  rw [eq] at hx
  have u := mem_sdiff.mp (hx.symm ▸ mem_singleton_self y : y ∈ b \ c)
  exact (u.2 (mem_sdiff.mp (hy.symm ▸ mem_singleton_self y : y ∈ c \ b)).1).elim

variable {k : ℕ}
private abbrev G (k : ℕ) := Fin (k + 2)
private abbrev triples := powersetCard 3 (univ : Finset L)
-- Reserve one group other than t for the forced singleton.
private def last (t : G k) := t.succAbove 0
private lemma other (t : G k) : last t ≠ t := Fin.succAbove_ne _ _
private def free (t : G k) := (univ.erase t).erase (last t)
private abbrev Data (k : ℕ) := Σ t : G k, ↥triples × (↥(free t) → L)

private lemma count (k : ℕ) : Fintype.card (Data k) = (k+2) * (10 * 5^k) := by
  have hf (t : G k) : (free t).card = k := by
    unfold free
    rw [card_erase_of_mem (by simp [other]), card_erase_of_mem (mem_univ _)]
    simp [G]
  simp [Data, Fintype.card_sigma, hf, triples, L,
    show Nat.choose 5 3 = 10 by decide, G]

-- The temporary zero in the reserved group is ignored by block.
private def preliminary (d : Data k) (i : G k) : Finset L :=
  if i = d.1 then d.2.1.val else
  if h : i ∈ free d.1 then {d.2.2 ⟨i,h⟩} else {0}

private def block (d : Data k) (i : G k) : Finset L :=
  if i = last d.1 then {-(∑ j ∈ univ.erase (last d.1), score (preliminary d j))}
  else preliminary d i

private lemma shape (d : Data k) (i : G k) :
    (block d i).card = 1 + if i = d.1 then 2 else 0 := by
  have ht := (mem_powersetCard.mp d.2.1.property).2
  by_cases h : i = d.1
  · subst i
    simp [block, (other d.1).symm, preliminary, ht]
  simp [block, preliminary, h]
  split_ifs <;> simp

private lemma checkSum (d : Data k) : ∑ i, score (block d i) = 0 := by
  rw [← sum_erase_add _ _ (mem_univ (last d.1))]
  have h : ∑ i ∈ univ.erase (last d.1), score (block d i) =
      ∑ i ∈ univ.erase (last d.1), score (preliminary d i) :=
    sum_congr rfl fun i hi => by rw [block, ite_eq_right (mem_erase.mp hi).1]
  rw [h, block, ite_eq_left rfl]
  simp [score]

private lemma decode : Function.Injective (block (k := k)) := by
  rintro ⟨t,s,f⟩ ⟨u,v,g⟩ h
  have a := congrArg Finset.card (congrFun h t)
  rw [shape, shape] at a
  have tu : t = u := by by_contra hn; simp [hn] at a
  subst u
  have sv := congrFun h t
  simp [block, preliminary, (other t).symm] at sv
  subst v
  have fg : f = g := by
    funext i
    have hi := i.property
    have hj := (mem_erase.mp hi).1
    have ht := (mem_erase.mp (mem_erase.mp hi).2).1
    simpa [block, preliminary, hj, ht, hi] using congrFun h i.val
  subst g
  rfl

private abbrev Point (k : ℕ) := Σ _ : G k, L
private def edge (d : Data k) : Finset (Point k) := univ.sigma (block d)

private lemma size (d : Data k) : (edge d).card = k + 4 := by
  simp [edge, card_sigma, shape, sum_add_distrib, G]

private lemma cancel (a b c : Data k) (h : edge a ∪ edge b = edge a ∪ edge c) :
    b = c := by
  have localEq (i : G k) : block a i ∪ block b i = block a i ∪ block c i := by
    ext x
    simpa [edge] using Finset.ext_iff.mp h (⟨i,x⟩ : Point k)
  -- An even difference cannot fit inside a singleton.
  have rest (i : G k) (hi : i ≠ a.1) : block b i = block c i := by
    have bound := budget (localEq i)
    have h₁ := card_sdiff_add_card_inter (block b i) (block c i)
    have h₂ := card_sdiff_add_card_inter (block c i) (block b i)
    rw [inter_comm] at h₂
    rw [shape, ite_eq_right hi] at bound
    rw [shape] at h₁ h₂
    apply Finset.Subset.antisymm <;> apply sdiff_eq_empty_iff_subset.mp <;>
      apply card_eq_zero.mp <;> split_ifs at * <;> omega
  have recover {M : Type} [AddCommMonoid M] [IsCancelAdd M] (f : Finset L → M)
      (he : ∑ i, f (block b i) = ∑ i, f (block c i)) :
      f (block b a.1) = f (block c a.1) := by
    rw [← sum_erase_add _ _ (mem_univ a.1), ← sum_erase_add _ (fun i => f (block c i))
      (mem_univ a.1)] at he
    exact add_left_cancel ((congrArg (· + f (block b a.1))
      (sum_congr (s₁ := univ.erase a.1) rfl (fun i hi =>
        congrArg f (rest i (mem_erase.mp hi).1)))).symm.trans he)
  apply decode
  funext i
  by_cases hi : i = a.1
  · subst i
    exact exchange (localEq _) (by simp [shape])
      (recover card (by simpa only [edge, card_sigma] using (size b).trans (size c).symm))
      (recover score ((checkSum b).trans (checkSum c).symm))
  exact rest i hi

/-- One triple, k free singletons, and one forced singleton. -/
theorem construction (k : ℕ) :
    ∃ H : Finset (Finset (Fin ((k+2)*5))), Valid (k+4) H ∧
      H.card = (k+2) * (10 * 5^k) := by
  rw [← count]
  exact realize (by simp [Point, G, L, Fintype.card_sigma]) edge size cancel

private theorem appendGroup {n r : ℕ} {H : Finset (Finset (Fin n))}
    (h : Valid r H) (q : ℕ) :
    ∃ K : Finset (Finset (Fin (n+q))), Valid (r+1) K ∧ K.card = H.card * q := by
  let E (i : ↥H × Fin q) := i.1.val.disjSum {i.2}
  rw [← Fintype.card_coe H, ← Fintype.card_fin q, ← Fintype.card_prod]
  refine realize (by simp) E (fun i => by simp [E, h.1 _ i.1.property]) ?_
  intro a b c he
  apply Prod.ext
  · apply Subtype.ext
    apply h.2 _ a.1.property _ b.1.property _ c.1.property
    ext x
    simpa [E] using Finset.ext_iff.mp he (.inl x)
  · have hb := Finset.ext_iff.mp he (.inr b.2)
    have hc := Finset.ext_iff.mp he (.inr c.2)
    simp [E] at hb hc
    grind

theorem balanced (r : ℕ) (hr : 8 ≤ r) : P r (4*r-2) = 9 * 4^(r-2) := by
  let f := fun j => (4*r-2+j)/r
  have h0 : f 0 = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h1 : f 1 = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  change ∏ j ∈ range r, f j = _
  rw [show range r = range (2+(r-2)) by congr 1; omega, prod_range_add]
  have he : ∏ j ∈ range (r-2), f (2+j) = ∏ _j ∈ range (r-2), 4 := by
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [he, prod_const, card_range, prod_range_succ, prod_range_succ, h0, h1]
  simp

/-- A strict violation of the integer bound at each rank starting at eight. -/
theorem counterexample (r : ℕ) (hr : 8 ≤ r) :
    ∃ H : Finset (Finset (Fin (4*r-2))), Valid r H ∧ P r (4*r-2) < H.card := by
  rw [balanced r hr]
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨H,h,e⟩ := construction 4
    exact ⟨H,h,e.symm ▸ (by decide : 9 * 4^(8-2) < 6*(10*5^4))⟩
  | succ r hr ih =>
    obtain ⟨H,h,e⟩ := ih
    rw [show 4*(r+1)-2 = 4*r-2+4 by omega]
    obtain ⟨K,hK,hc⟩ := appendGroup h 4
    refine ⟨K,hK,?_⟩
    rw [hc, show r+1-2 = r-2+1 by omega, pow_succ, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right e (by decide)

/- For the eventual result, replace every point by m copies. -/
private theorem blowup {s r n m : ℕ} {H : Finset (Finset (Fin s))}
    (h : Valid r H) (hn : s*m ≤ n) :
    ∃ K : Finset (Finset (Fin n)), Valid r K ∧ K.card = H.card * m^r := by
  let I := Σ e : ↥H, ↥e.val → Fin m
  let E (i : I) := univ.image (fun x : ↥i.1.val => (x.val, i.2 x))
  have sizeI : Fintype.card I = H.card * m^r := by
    rw [Fintype.card_sigma]
    simp [fun e : ↥H => h.1 _ e.property]
  have project (i : I) : (E i).image Prod.fst = i.1.val := by
    ext x
    simp [E, image_image, Function.comp_def]
  have unique (i : I) (x : Fin s) (y z : Fin m)
      (hy : (x,y) ∈ E i) (hz : (x,z) ∈ E i) : y = z := by
    obtain ⟨u, _, hu⟩ := mem_image.mp hy
    obtain ⟨v, _, hv⟩ := mem_image.mp hz
    have uv : u = v := Subtype.ext ((Prod.mk.inj hu).1.trans (Prod.mk.inj hv).1.symm)
    subst v
    exact (Prod.mk.inj hu).2.symm.trans (Prod.mk.inj hv).2
  rw [← sizeI]
  refine realize (by simpa using hn) E ?_ ?_
  · intro i
    unfold E
    rw [card_image_of_injective, card_univ, Fintype.card_coe,
      h.1 _ i.1.property]
    exact fun _ _ he => Subtype.ext (Prod.mk.inj he).1
  rintro a ⟨b,f⟩ ⟨c,g⟩ he
  have hp := congrArg (Finset.image Prod.fst) he
  simp only [image_union, project] at hp
  have bc : b = c := Subtype.ext (h.2 _ a.1.property _ b.property _ c.property hp)
  subst c
  suffices f = g by subst g; rfl
  funext x
  have hf : (x.val, f x) ∈ E ⟨b,f⟩ := mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hg : (x.val, g x) ∈ E ⟨b,g⟩ := mem_image.mpr ⟨x, mem_univ _, rfl⟩
  rcases mem_union.mp (he ▸ mem_union_right (E a) hf : (x.val, f x) ∈ E a ∪ E ⟨b,g⟩)
    with af | gf
  · rcases mem_union.mp (he.symm ▸ mem_union_right (E a) hg :
        (x.val, g x) ∈ E a ∪ E ⟨b,f⟩) with ag | fg
    · exact unique a _ _ _ af ag
    · exact unique ⟨b,f⟩ _ _ _ hf fg
  exact unique ⟨b,g⟩ _ _ _ gf hg

-- Allow any fixed additive slack d per part, so rounding costs disappear
-- in the induction. At rank nine use 35/9 < 39/10 < 218750^(1/9).
private theorem slack (r : ℕ) (hr : 9 ≤ r) (d : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ n ≥ r*q, ∃ H : Finset (Finset (Fin n)),
      Valid r H ∧ (q+d)^r < H.card := by
  induction r, hr using Nat.le_induction generalizing d with
  | base =>
    refine ⟨350*d+1365, ?_⟩
    intro q hq n hn
    let m := 9*q/35
    have hm : 35*m ≤ n := by unfold m; omega
    have hpos : 0 < m := by unfold m; omega
    have hscale : (q+d)*10 ≤ 39*m := by unfold m; omega
    obtain ⟨H,h,hc⟩ := construction 5
    obtain ⟨K,hK,e⟩ := blowup h hm
    refine ⟨K,hK,?_⟩
    rw [e, hc]
    apply Nat.lt_of_mul_lt_mul_right (a := 10^9)
    calc
      (q+d)^9 * 10^9 = ((q+d)*10)^9 := (mul_pow ..).symm
      _ ≤ (39*m)^9 := Nat.pow_le_pow_left hscale _
      _ = 39^9 * m^9 := mul_pow ..
      _ < (7*(10*5^5)*10^9) * m^9 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 7*(10*5^5)*m^9 * 10^9 := by ring
  | succ r hr ih =>
    obtain ⟨Q,hQ⟩ := ih (2*d)
    refine ⟨Q+d+1, ?_⟩
    intro q hq n hn
    rw [Nat.succ_mul] at hn
    have hd : d ≤ r*d := Nat.le_mul_of_pos_left d (by omega)
    have hsmall : r*(q-d) ≤ n-(q+d) := by rw [Nat.mul_sub]; omega
    obtain ⟨H,h,hc⟩ := hQ (q-d) (by omega) _ hsmall
    rw [show q-d+2*d = q+d by omega] at hc
    have step := appendGroup h (q+d)
    have hsum : n-(q+d)+(q+d) = n := by
      have : r*d ≤ r*q := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [hsum] at step
    obtain ⟨K,hK,e⟩ := step
    refine ⟨K,hK,?_⟩
    rw [e, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)

/-- At each fixed rank starting at nine, every sufficiently large order works. -/
theorem eventual (r : ℕ) (hr : 9 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Finset (Finset (Fin n)), Valid r H ∧ P r n < H.card := by
  obtain ⟨Q,hQ⟩ := slack r hr 1
  refine ⟨Q*r, ?_⟩
  intro n hn
  obtain ⟨H,h,hc⟩ := hQ (n/r) ((Nat.le_div_iff_mul_le (by omega)).2 hn) n
    (Nat.mul_div_le n r)
  refine ⟨H,h,lt_of_le_of_lt ?_ hc⟩
  calc
    P r n ≤ ∏ _j ∈ range r, (n/r+1) := by
      refine prod_le_prod fun j hj => ?_
      have hj' := mem_range.mp hj
      have := Nat.div_le_div_right (show n+j ≤ n+r by omega) (c := r)
      rwa [Nat.add_div_right _ (by omega)] at this
    _ = _ := by simp

end CancellableExamples
