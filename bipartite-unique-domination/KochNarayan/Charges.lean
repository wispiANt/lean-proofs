module

public import KochNarayan.Exchange
public import KochNarayan.Opt

@[expose] public section

namespace KN
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

lemma mass {α : Type} (s : Finset α) (n : ℤ) : (∑ _ ∈ s, n) = s.card * n := by
  simp

lemma lower {α : Type} {s : Finset α} {f : α → ℤ} {n : ℤ}
    (h : ∀ i ∈ s, n ≤ f i) : (s.card : ℤ)*n ≤ ∑ i ∈ s, f i := by
  rw [← mass]; exact sum_le_sum h

lemma pay {α : Type} {s : Finset α} {i : α} {f : α → ℤ}
    (hi : i ∈ s) (h : ∀ j ∈ s, 0 ≤ f j) : f i ≤ ∑ j ∈ s, f j :=
  single_le_sum h hi

lemma pay2 {α : Type} {s : Finset α} {i j : α} {f : α → ℤ}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (h : ∀ k ∈ s, 0 ≤ f k) :
    f i + f j ≤ ∑ k ∈ s, f k := by
  classical
  rw [← add_sum_erase _ _ hi]
  exact (add_le_add_iff_left _).mpr (pay (mem_erase.mpr ⟨ne.symm,hj⟩)
    (fun k hk => h k (mem_of_mem_erase hk)))

lemma vanish {α : Type} {s : Finset α} {f : α → ℤ} (h : ∀ k ∈ s, 0 ≤ f k)
    (e : ∑ k ∈ s, f k ≤ 0) {i} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((pay hi h).trans e) (h i hi)

/-- At least one contribution per index except a reference index.
Witnesses for different indices must be disjoint. -/
lemma gather {α β : Type} (s : Finset α) (t : Finset β) (p : α → β → Prop) [∀ i, DecidablePred (p i)]
    (f : β → ℤ) (hf : ∀ x ∈ t, 0 ≤ f x) (n : ℤ) (_hn : 0 ≤ n)
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ t, p i x → p j x → i = j)
    (each : ∀ i ∈ s, n ≤ ∑ x ∈ t.filter (p i), f x) :
    s.card*n ≤ ∑ x ∈ t, f x := by
  refine (lower each).trans ?_
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  by_cases e : ∃ i ∈ s, p i x
  · obtain ⟨i,hi,he⟩ := e
    rw [sum_eq_single_of_mem i hi (by
      intro j hj ne; exact if_neg (fun h => ne (dis j hj i hi x hx h he))),if_pos he]
  rw [sum_eq_zero (fun i hi => if_neg (fun h => e ⟨i,hi,h⟩))]
  exact hf _ hx

namespace Net
variable (M : Net V)

def miss (x i : V) := ∑ v ∈ M.pool i, bit (¬M.G x v)
def block (i j : V) := ∑ v ∈ M.pool j, M.miss v i
def excess (i : V) : ℤ := (M.pool i).card - (2 : ℤ)
def loss (i j : V) := M.block i j - 2 - bit (M.G i j)
def L (c : Bool) := ∑ i ∈ M.A c, ∑ j ∈ M.A (!c), M.loss i j
def alpha (c : Bool) := ∑ i ∈ M.A c, M.excess i
def a (c : Bool) : ℤ := (M.A c).card
def r (c : Bool) : ℤ := M.alpha c + (M.X c).card
def d (x : V) : ℤ := (M.I x).card
def hits (x y : V) := ∃ i ∈ M.I y, M.full x i
def charge (x y : V) := bit (¬M.G x y ∧ M.hits x y)
def z (c : Bool) (x : V) := ∑ j ∈ M.A (!c), M.miss x j
def cost (c : Bool) (x : V) := M.z c x + ∑ y ∈ M.X (!c), M.charge x y
def k (c : Bool) (x : V) := M.d x - M.cost c x
def K (c : Bool) := ∑ x ∈ M.X c, (M.k c x - 1)

variable {M} {c : Bool} {x y i j v : V}

omit [Fintype V] in
lemma rev (M : Net V) (x y : V) : M.G x y ↔ M.G y x := ⟨M.sym,M.sym⟩
lemma block_rev (M : Net V) (i j : V) : M.block i j = M.block j i := by
  unfold block miss
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [rev M v u]

lemma loss_rev (M : Net V) (i j : V) : M.loss i j = M.loss j i := by
  unfold loss; rw [block_rev M i j,rev M i j]

lemma L_rev (M : Net V) (c : Bool) : M.L (!c) = M.L c := by
  unfold L; rw [Bool.not_not,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => M.loss_rev j i

lemma ex_nn (hi : i ∈ M.A c) : 0 ≤ M.excess i := by
  have := two (ma.mp hi).1
  unfold excess; omega

lemma alpha_nn (M : Net V) (c : Bool) : 0 ≤ M.alpha c :=
  sum_nonneg fun _ hi => ex_nn hi
lemma r_nn (M : Net V) (c : Bool) : 0 ≤ M.r c := by
  have := M.alpha_nn c; unfold r; omega

lemma miss_nn (M : Net V) (x i : V) : 0 ≤ M.miss x i :=
  sum_nonneg fun _ _ => bit_nn _
lemma miss_one (hv : v ∈ M.pool i) (e : ¬M.G x v) : 1 ≤ M.miss x i := by
  have h := pay (f:=fun w => bit (¬M.G x w)) hv (fun _ _ => bit_nn _)
  (try dsimp only at h)
  rw [yes e] at h
  exact h
lemma miss_two {w} (hv : v ∈ M.pool i) (hw : w ∈ M.pool i)
    (ne : v ≠ w) (e : ¬M.G x v) (f : ¬M.G x w) : 2 ≤ M.miss x i := by
  have h := pay2 (f:=fun u => bit (¬M.G x u)) hv hw ne (fun _ _ => bit_nn _)
  (try dsimp only at h)
  rw [yes e,yes f] at h
  exact h

lemma nonfull (h : ¬M.full x i) : 1 ≤ M.miss x i := by
  unfold full at h
  push Not at h
  obtain ⟨v,hv,e⟩ := h
  exact miss_one hv e

lemma full_zero (h : M.full x i) : M.miss x i = 0 :=
  sum_eq_zero fun _ hv => no (not_not.mpr (h _ hv))

lemma singleMiss (h : M.miss x i ≤ 1) (hv : v ∈ M.pool i) (n : ¬M.G x v)
    (w) (hw : w ∈ M.pool i) (ne : w ≠ v) : M.G x w := by
  by_contra e
  have := miss_two hw hv ne e n
  omega

lemma block_ge (h : ∀ v ∈ M.pool j, ¬M.full v i) :
    (M.pool j).card ≤ M.block i j := by
  simpa [block] using lower (s:=M.pool j) (f:=fun v => M.miss v i)
    (fun v hv => nonfull (h v hv))

lemma tight (h : ∀ v ∈ M.pool j, ¬M.full v i) (e : M.block i j ≤ (M.pool j).card)
    (hv : v ∈ M.pool j) : M.miss v i = 1 := by
  have u := vanish (f:=fun w => M.miss w i-1) (s:=M.pool j)
    (fun w hw => sub_nonneg.mpr (nonfull (h w hw))) (by
      rw [sum_sub_distrib,mass]; unfold block at e; linarith) hv
  (try dsimp only at u)
  omega

lemma blocked (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (hx : x ∉ M.D) (e : M.G x i) (f : M.full x j) :
    ∀ v ∈ M.pool j, ¬M.full v i :=
  fun _ hv g => opposite hi hj hx (mp.mp hv).1 e (parent hv)
    (fun _ h _ => g _ h) (fun _ h _ => f _ h)

/-- In a center-edge block, equality at the smaller pool size would force
both projections of the missing edges to be bijective. Any missing pair
would then permit a two-center replacement. -/
lemma block_bound (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) :
    min (M.excess i) (M.excess j) ≤ M.loss i j := by
  unfold excess loss
  by_cases e : M.G i j
  · rw [yes e]
    have p : ∀ v ∈ M.pool j, ¬M.full v i :=
      fun v hv => edgeMiss (ma.mp hi).1 (ma.mp hj).1 e (mp.mp hv).1
    have q : ∀ u ∈ M.pool i, ¬M.full u j :=
      fun u hu => edgeMiss (ma.mp hj).1 (ma.mp hi).1 (M.sym e) (mp.mp hu).1
    have hp := block_ge p
    have hq := block_ge q
    rw [block_rev M j i] at hq
    by_contra! lt
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (M.pool j).card by
      have := two (ma.mp hj).1; omega)
    have n := p v hv
    unfold full at n
    push Not at n
    obtain ⟨u,hu,miss⟩ := n
    exact opposite hi hj (mp.mp hu).1 (mp.mp hv).1 (parent hu) (parent hv)
      (singleMiss (tight p (by omega) hv).le hu miss)
      (singleMiss (tight q (by rw [block_rev]; omega) hu).le hv (fun h => miss (M.sym h)))
  rw [no e]
  by_cases full : ∃ u ∈ M.pool i, M.full u j
  · obtain ⟨u,hu,f⟩ := full
    have := block_ge (blocked hi hj (mp.mp hu).1 (parent hu) f)
    omega
  push Not at full
  have := block_ge full
  rw [block_rev M j i] at this
  omega

lemma loss_nn (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) : 0 ≤ M.loss i j :=
  (le_min (ex_nn hi) (ex_nn hj)).trans (block_bound hi hj)

omit [Fintype V] in
lemma minSum {s : Finset V} {f : V → ℤ} (hf : ∀ i ∈ s, 0 ≤ f i) {n : ℤ} (hn : 0 ≤ n) :
    min (∑ i ∈ s, f i) n ≤ ∑ i ∈ s, min (f i) n := by
  induction s using Finset.induction_on with
  | empty => simp [hn]
  | @insert i s hi ih =>
    have recu := ih (fun j hj => hf j (mem_insert_of_mem hj))
    have := hf i (mem_insert_self ..)
    rw [sum_insert hi,sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl recu)
    have := sum_nonneg (s:=s) (f:=f) (fun j hj => hf j (mem_insert_of_mem hj))
    simp only [min_def]; split_ifs <;> omega

lemma L_min (M : Net V) (c : Bool) : min (M.alpha c) (M.alpha (!c)) ≤ M.L c := by
  refine (minSum (s:=M.A c) (f:=M.excess) (fun _ hi => ex_nn hi) (M.alpha_nn (!c))).trans ?_
  apply sum_le_sum
  intro i hi
  rw [min_comm]
  refine (minSum (fun _ hj => ex_nn hj) (ex_nn hi)).trans ?_
  exact sum_le_sum fun j hj => by rw [min_comm]; exact block_bound hi hj

lemma z_le (M : Net V) (c : Bool) (x : V) : M.z c x ≤ M.cost c x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => bit_nn _)
lemma z_nn (M : Net V) (c : Bool) (x : V) : 0 ≤ M.z c x :=
  sum_nonneg fun _ _ => M.miss_nn _ _
lemma kd (M : Net V) (c : Bool) (x : V) : M.k c x ≤ M.d x :=
  sub_le_self _ ((M.z_nn c x).trans (M.z_le c x))
lemma da (hx : x ∈ M.X c) : M.d x ≤ M.a c := by
  unfold d a; exact_mod_cast card_le_card (inside (mx.mp hx).1)
lemma d2 (hx : x ∈ M.X c) : 2 ≤ M.d x := by
  unfold d; exact_mod_cast (mx.mp hx).2

lemma exclusive (hx : x ∈ M.X c) (hy : y ∈ M.X (!c)) :
    M.hits x y → ¬M.hits y x := by
  rintro ⟨j,hj,f⟩ ⟨i,hi,g⟩
  exact opposite (inside (mx.mp hx).1 hi) (inside (mx.mp hy).1 hj)
    (mu.mp (mx.mp hx).1).1 (mu.mp (mx.mp hy).1).1 (mi.mp hi).2 (mi.mp hj).2
    (fun _ h _ => g _ h) (fun _ h _ => f _ h)

omit [Fintype V] in
lemma pair_unique {k : V} (hi : i ≠ k) (_hj : j ≠ k)
    (e : ({k,i} : Finset V) = {k,j}) : i = j := by
  have h : i ∈ ({k,j} : Finset V) := by rw [← e]; simp
  simpa [hi] using h

/-- Count private misses for nonfull pools. Fix one full pool and pair it
with each remaining full pool. The exact two-center neighborhoods make
the resulting shared witnesses distinct. -/
lemma cost_bound (hx : x ∈ M.X c) (hy : y ∈ M.X (!c)) :
    M.d x ≤ M.cost (!c) y + bit (M.hits y x) := by
  let S := (M.I x).filter (M.full y)
  have hz : M.d x - S.card ≤ M.z (!c) y := by
    rw [z,Bool.not_not]
    have sub : M.I x \ S ⊆ M.A c := fun _ h => inside (mx.mp hx).1 (mem_sdiff.mp h).1
    have h := lower (s:=M.I x \ S) (f:=fun i => M.miss y i) (n:=1) (by
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact nonfull (fun f => b (mem_filter.mpr ⟨a,f⟩)))
    have e := card_sdiff_add_card_eq_card (show S ⊆ M.I x from filter_subset ..)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => M.miss_nn y i))
    (try dsimp only at h); unfold d; rw [mul_one] at h; omega
  rw [cost,Bool.not_not]
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨hix,fi⟩ := mem_filter.mp hi
    have h := gather (S.erase i) (M.X c) (fun j w => M.I w = {i,j}) (M.charge y)
      (fun _ _ => bit_nn _) 1 (by decide) (by
        intro j hj k hk w _ e f
        exact pair_unique (mem_erase.mp hj).1 (mem_erase.mp hk).1 (e.symm.trans f)) (by
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        obtain ⟨hjx,fj⟩ := mem_filter.mp hj
        obtain ⟨w,hw,eq,_,n⟩ := same hx hix hjx ne.symm (mu.mp (mx.mp hy).1).1 fi fj
        have e := pay (f:=M.charge y) (mem_filter.mpr ⟨hw,eq⟩ :
          w ∈ (M.X c).filter fun w => M.I w = {i,j}) (fun _ _ => bit_nn _)
        have hit : M.hits y w := ⟨i,by rw [eq]; simp,fi⟩
        rw [charge,yes (And.intro n hit)] at e; exact e)
    rw [yes (show M.hits y x from ⟨i,hix,fi⟩)]
    rw [mul_one] at h
    have := card_erase_add_one hi
    omega
  have e := not_nonempty_iff_eq_empty.mp hs
  rw [e,card_empty] at hz
  have h : 0 ≤ ∑ w ∈ M.X c, M.charge y w := sum_nonneg fun _ _ => bit_nn _
  have := bit_nn (M.hits y x)
  omega

lemma k_pair (hx : x ∈ M.X c) (hy : y ∈ M.X (!c)) :
    M.k c x + M.k (!c) y ≤ 1 := by
  have u := cost_bound hx hy
  have v := cost_bound hy (by simpa using hx : x ∈ M.X (!!c))
  rw [Bool.not_not] at v
  have e := exclusive hx hy
  unfold k
  by_cases h : M.hits x y
  · rw [no (e h)] at u
    rw [yes h] at v; omega
  rw [no h] at v
  have := bit_le (M.hits y x)
  omega

end Net
end
end KN
