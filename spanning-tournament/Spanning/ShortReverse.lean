module

public import Spanning.EulerRisk
public import Spanning.ShortWeight

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k m d : Nat} {D : Digraph n} {P : List (Fin n)} {E : TokenEdges n}

theorem tokens_rev (D : Digraph n) (P : List (Fin n)) :
    tokens (rev D) P = tokens D P := by
  have same : digons (rev D) = digons D := by
    funext i j
    exact propext and_comm
  have link : Link (rev D) = Link D := by
    funext i j
    cases i <;> cases j <;> simp only [Link,same]
  unfold tokens
  generalize none :: P.map some = L
  induction L with
  | nil => rfl
  | cons i L ih => simp only [build,link,ih]

private def SplitCounts (E : TokenEdges n) (s : List (Token n)) :=
  ∀ p : Token n → Bool, (s.filter p).length + ((s.map Prod.swap).filter p).length =
    ((ends E).filter p).length

private theorem compare_sum (sw : ∀ x y, (x,y) ∈ E → y = x.swap) (f g : List (Token n) → Nat)
    (le : ∀ s, SplitCounts E s → f s ≤ g s) : pairSum E f ≤ pairSum E g := by
  induction E generalizing f g with
  | nil => exact le [] (by intro p; rfl)
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain rfl := sw x y (List.mem_cons_self ..)
    specialize ih (fun i j ij => sw i j (List.mem_cons_of_mem _ ij))
    rw [pairSum,pairSum]
    apply Nat.add_le_add
    · apply ih
      intro s hs
      apply le
      intro p
      specialize hs p
      cases a : p x <;> cases b : p x.swap <;>
        simp [ends,a,b] at * <;> omega
    apply ih
    intro s hs
    apply le
    intro p
    specialize hs p
    cases a : p x <;> cases b : p x.swap <;>
      simp [ends,a,b] at * <;> omega

private theorem swap_sum (sw : ∀ x y, (x,y) ∈ E → y = x.swap) (f : List (Token n) → Nat) :
    pairSum E (fun s => f (s.map Prod.swap)) = pairSum E f := by
  induction E generalizing f with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain rfl := sw x y (List.mem_cons_self ..)
    specialize ih (fun i j ij => sw i j (List.mem_cons_of_mem _ ij))
    simp only [pairSum,List.map_cons,Prod.swap_swap]
    rw [ih (fun s => f (x.swap::s)),ih (fun s => f (x::s)),Nat.add_comm]

private theorem swap_mem {s : List (Token n)} (x : Token n) :
    x ∈ s.map Prod.swap ↔ x.swap ∈ s := by
  constructor
  · rintro h
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp h
    simpa using h
  intro h
  exact List.mem_map.mpr ⟨_,h,Prod.swap_swap _⟩

theorem orient_rev (D : Digraph n) (s : List (Token n)) :
    orient (rev D) (s.map Prod.swap) = rev (orient D s) := by
  funext i j
  simp only [orient,rev,Forced,swap_mem,Prod.swap_prod_mk]

private theorem swap_selection {s : List (Token n)} (sc : Semicomplete D) (np : P.Nodup)
    (sel : Triple.Selects (tokens D P) s) :
    Triple.Selects (tokens (rev D) P) (s.map Prod.swap) := by
  rw [tokens_rev]
  constructor
  · rintro ⟨a,b⟩ ab
    obtain ⟨hb,ha,ba⟩ := (tokens_mem sc np b a).mp (sel.1 ((swap_mem _).mp ab))
    exact (tokens_mem sc np a b).mpr ⟨ha,hb,link_symm _ _ _ ba⟩
  intro x y xy
  have e := sel.2 x y xy
  rw [swap_mem,swap_mem,(tokens_pair xy).1,Prod.swap_swap]
  rw [(tokens_pair xy).1] at e
  exact ⟨fun h h' => e.mp h' h,fun h => byContradiction fun a => h (e.mpr a)⟩

private theorem expand_safe {s : List (Token n)} (sc : Semicomplete D) (np : P.Nodup)
    (inside : ∀ i j, D i j → D j i → i ∈ P ∧ j ∈ P)
    (degree : ∀ i ∈ P, 2*k-2 ≤ indeg D i ∧ 2*k ≤ weight D i)
    (sel : Triple.Selects (tokens D P) s) (ns : s.Nodup)
    (bal : Balanced Prod.fst (tokenHalf D P) (sites n) s)
    (avoid : ∀ X : List (Fin n), X.Sublist P → 3 ≤ X.length → X.length ≤ m → ¬ Risk D P k X s) :
    Expands k m P (orient D s) := by
  intro X Y bad sub hi
  obtain ⟨lo,lim,fail⟩ := euler_bad sc np inside degree sel ns bal bad sub
  obtain ⟨Z,zp,pm⟩ := subset_perm_sublist np bad.nx sub
  have eq := pm.length_eq
  have fz := (fails_perm pm).mp fail
  apply avoid Z zp (by omega) (by omega)
  refine ⟨fun i iz => ?_,?_,fz⟩
  · rw [← eq]
    exact lim _ (pm.mem_iff.mpr iz)
  have := fz.1
  omega

private theorem base_swap (sc : Semicomplete D) (np : P.Nodup)
    (inside : ∀ i j, D i j → D j i → i ∈ P ∧ j ∈ P)
    (s : List (Token n)) (cnt : SplitCounts (tokens D P) s) :
    base D P s = base (rev D) P (s.map Prod.swap) := by
  have eq : tokenHalf (rev D) P = tokenHalf D P := by
    funext i
    unfold tokenHalf
    rw [tokens_rev]
  have bal : Balanced Prod.fst (tokenHalf D P) (sites n) s ↔
      Balanced Prod.fst (tokenHalf D P) (sites n) (s.map Prod.swap) := by
    constructor <;> intro h i hi <;>
      have ev := even_tokens sc np inside i hi <;>
      have q := cnt (atSite Prod.fst i) <;> specialize h i hi <;> omega
  simp only [base,charge,eq,bal]

/-- The cost bound for one direction, with ambient order n. -/
def ShortRisk (D : Digraph n) (k m d : Nat) (cost : Nat → Nat) : Prop :=
  ∀ X : List (Fin n), X ⊆ List.finRange n → X.Nodup → 3 ≤ X.length → X.length ≤ m →
    (∀ i ∈ X, tokenHalf D (List.finRange n) (some i) ≤ k+X.length-1) →
    (locked D X).length ≤ k-1 →
    d * binom n X.length *
      pairSum (tokens D (List.finRange n)) (fun s =>
        if Risk D (List.finRange n) k X s then base D (List.finRange n) s else 0)
      ≤ cost X.length * pairSum (tokens D (List.finRange n)) (base D (List.finRange n))

private theorem all_risks {cost : Nat → Nat} (bound : ShortRisk D k m d cost)
    (X : List (Fin n)) (sub : X ⊆ List.finRange n) (nx : X.Nodup)
    (lo : 3 ≤ X.length) (hi : X.length ≤ m) :
    d * binom n X.length *
      pairSum (tokens D (List.finRange n)) (fun s =>
        if Risk D (List.finRange n) k X s then base D (List.finRange n) s else 0)
      ≤ cost X.length * pairSum (tokens D (List.finRange n)) (base D (List.finRange n)) := by
  by_cases valid : (∀ i ∈ X, tokenHalf D (List.finRange n) (some i) ≤ k+X.length-1) ∧
      (locked D X).length ≤ k-1
  · exact bound X sub nx lo hi valid.1 valid.2
  have no (s) : ¬ Risk D (List.finRange n) k X s := fun r => valid ⟨r.1,r.2.1⟩
  simp [no,pairSum_const]

private theorem twice_cost (l : List Nat) (cost : Nat → Nat) :
    (l.map (fun i => 2 * cost i)).sum = 2 * (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

/-- Taking the other endpoint of every pair reverses every chosen arc.
The two directions can therefore use the same balanced sample. -/
theorem short_reverse {cost : Nat → Nat} (sc : Semicomplete D)
    (degree : ∀ i, 2*k-2 ≤ indeg D i ∧ 2*k ≤ weight D i)
    (dual : ∀ i, 2*k-2 ≤ indeg (rev D) i ∧ 2*k ≤ weight (rev D) i)
    (hd : 0 < d) (small : 2*((List.range (m+1)).map cost).sum < d)
    (fw : ShortRisk D k m d cost) (bw : ShortRisk (rev D) k m d cost) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Expands k m (List.finRange n) T ∧
      Expands k m (List.finRange n) (rev T) := by
  let P := List.finRange n
  have np : P.Nodup := List.nodup_finRange n
  have inside (i j) (_ : D i j) (_ : D j i) : i ∈ P ∧ j ∈ P := by simp [P]
  have sw : ∀ x y, (x,y) ∈ tokens D P → y = x.swap := fun _ _ h => (tokens_pair h).1
  have pos : 0 < pairSum (tokens D P) (base D P) :=
    balance_positive (sites_nd n) (even_tokens sc np inside)
  have eq : pairSum (tokens (rev D) P) (base (rev D) P) ≤ pairSum (tokens D P) (base D P) := by
    rw [tokens_rev,← swap_sum sw]
    exact compare_sum sw _ _ fun s h => Nat.le_of_eq (base_swap sc np inside s h).symm
  let bad (X : List (Fin n)) (s : List (Token n)) :=
    Risk D P k X s ∨ Risk (rev D) P k X (s.map Prod.swap)
  have row (X : List (Fin n)) (sub : X ⊆ P) (nx : X.Nodup)
      (lo : 3 ≤ X.length) (hi : X.length ≤ m) :
      d * binom n X.length * pairSum (tokens D P) (fun s => @ite Nat (bad X s) (propDecidable _) (base D P s) 0) ≤
        2 * cost X.length * pairSum (tokens D P) (base D P) := by
    let a (s : List (Token n)) := if Risk D P k X s then base D P s else 0
    let b (s : List (Token n)) := if Risk (rev D) P k X s then base (rev D) P s else 0
    have total : pairSum (tokens D P) (fun s => @ite Nat (bad X s) (propDecidable _) (base D P s) 0) ≤
        pairSum (tokens D P) a + pairSum (tokens (rev D) P) b := by
      rw [tokens_rev,← swap_sum sw b,← pairSum_add]
      apply compare_sum sw
      intro s h
      have e := base_swap sc np inside s h
      unfold a b bad
      split <;> split <;> split <;> grind
    apply Nat.le_trans (Nat.mul_le_mul_left _ total)
    rw [Nat.mul_add,Nat.two_mul,Nat.add_mul]
    exact Nat.add_le_add (all_risks fw X sub nx lo hi)
      (Nat.le_trans (all_risks bw X sub nx lo hi) (Nat.mul_le_mul_left _ eq))
  let good (s : List (Token n)) := ∀ X : List (Fin n), X.Sublist P → 3 ≤ X.length →
    X.length ≤ m → ¬ bad X s
  have win : 0 < pairSum (tokens D P) (fun s => if good s then base D P s else 0) :=
    union_bound _ P np (show P.length ≤ n by simp [P]) _ pos bad (fun i => 2*cost i) hd
      (by rw [twice_cost]; exact small) row
  have joint : 0 < pairSum (tokens D P) (fun s =>
      if good s then base (rev D) P (s.map Prod.swap) * base D P s else 0) := by
    apply Nat.lt_of_lt_of_le win
    apply compare_sum sw
    intro s hs
    rw [← base_swap sc np inside s hs]
    unfold base charge
    split <;> (try split) <;> simp
  obtain ⟨s,ns,sel,w⟩ := Triple.positive_nodup (tokens_nodup sc np) _ joint
  split at w
  case isFalse => contradiction
  rename_i safe
  have bs := Nat.pos_of_mul_pos_left w
  have bt := Nat.pos_of_mul_pos_right w
  unfold base charge at bs bt
  split at bs
  case isFalse => contradiction
  rename_i bal
  split at bt
  case isFalse => contradiction
  rename_i bal'
  refine ⟨orient D s,orient_tournament sc np inside sel,orient_subgraph sc np sel,
    expand_safe sc np inside (fun i _ => degree i) sel ns bal
      (fun X sub lo hi h => safe X sub lo hi (.inl h)),?_⟩
  rw [← orient_rev]
  have nt : (s.map Prod.swap).Nodup := List.Pairwise.map _ (fun _ _ ne e =>
    ne (by simpa using congrArg Prod.swap e)) ns
  exact expand_safe (rev_sc sc) np (fun i j ij ji => inside i j ji ij)
    (fun i _ => dual i) (swap_selection sc np sel) nt bal'
    (fun X sub lo hi h => safe X sub lo hi (.inr h))

end Spanning.Euler
