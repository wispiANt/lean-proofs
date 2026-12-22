module

public import EH26.Stream82

/-! Reduction of `Cofinal.Bound FlatFamily y` to a finite rational certificate.

* The huge alphabet `List.range (cap k - 1)` of `Family.menu` is replaced by
  `List.range L` when every law vanishes from letter `L` on (`sample_small`).
* The exact logarithmic codes `exactS` and `exactN` are replaced by rational
  lower and upper bounds for `atom n x` at finitely many masses `x`, each
  certified by one power comparison of `Bit.point x` (`leaves`).
* The maximum over all cups and caps is bounded by a pair potential (`Pot.runs`).
 -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH25.Opt.Log

theorem add_le_add' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

section Totals
variable {ι : Type}

theorem total_append (l₁ l₂ : List ι) (f : ι → Rat) :
    total (l₁ ++ l₂) f = total l₁ f + total l₂ f := by
  induction l₁ with
  | nil => simp only [List.nil_append, total]; grind
  | cons x xs ih => simp only [List.cons_append, total, ih]; grind

theorem total_zero (l : List ι) (f : ι → Rat) (h : ∀ x ∈ l, f x = 0) : total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]; grind

theorem total_map {κ : Type} (l : List ι) (g : ι → κ) (f : κ → Rat) :
    total (l.map g) f = total l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

theorem total_congr' (l : List ι) (f g : ι → Rat) (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_range {L M : Nat} (h : L ≤ M) (f : Nat → Rat) (z : ∀ a, L ≤ a → f a = 0) :
    total (List.range M) f = total (List.range L) f := by
  obtain ⟨d, rfl⟩ : ∃ d, M = L + d := ⟨M - L, by omega⟩
  rw [List.range_add, total_append, total_map, total_zero _ _ (fun a _ => z (L + a) (by omega))]
  grind

theorem total_padded (l : List ι) (f : Option ι → Rat) :
    total (padded l) f = f none + total l (fun a => f (some a)) := by
  unfold padded; rw [total, total_map]

theorem total_padded_range {L M : Nat} (h : L ≤ M) (f : Option Nat → Rat)
    (z : ∀ a, L ≤ a → f (some a) = 0) :
    total (padded (List.range M)) f = total (padded (List.range L)) f := by
  rw [total_padded, total_padded, total_range h _ z]

theorem total_nonneg (l : List ι) (f : ι → Rat) (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ total l f := by
  have z := total_le l (fun _ => 0) f h
  rwa [total_const, Rat.mul_zero] at z

end Totals

/-! ## 1. The alphabet of the menu can be cut to the letters in use -/

theorem pad_range {L M : Nat} (h : L ≤ M) (x : Nat → Rat) (z : ∀ a, L ≤ a → x a = 0) :
    pad (List.range M) x = pad (List.range L) x := by
  funext c
  cases c with
  | none => simp only [pad]; rw [total_range h x z]
  | some a => rfl

theorem merge_cut {L M : Nat} (h : L ≤ M) (g : Option Nat → Option Nat) (X : Option Nat → Rat)
    (z : ∀ a, L ≤ a → X (some a) = 0) (b : Option Nat) :
    merge (padded (List.range M)) g X b = merge (padded (List.range L)) g X b := by
  unfold merge
  apply total_padded_range h
  intro a ha
  simp [z a ha]

theorem partition_cut {L M : Nat} (h : L ≤ M) (g : Option Nat → Option Nat)
    (hg : ∀ c, Code.rank (g c) ≤ Code.rank c) (hh : Rat → Rat) (h0 : hh 0 = 0) (x : Nat → Rat)
    (z : ∀ a, L ≤ a → x a = 0) :
    partitionH (List.range M) (padded (List.range M)) g hh x =
      partitionH (List.range L) (padded (List.range L)) g hh x := by
  unfold partitionH entropy
  rw [pad_range h x z]
  have zz : ∀ a, L ≤ a → pad (List.range L) x (some a) = 0 := fun a ha => z a ha
  rw [total_congr' _ _ (fun b => hh (merge (padded (List.range L)) g (pad (List.range L) x) b))
    (fun b _ => by rw [merge_cut h g _ zz b])]
  apply total_padded_range h
  intro a ha
  have e : merge (padded (List.range L)) g (pad (List.range L) x) (some a) = 0 := by
    unfold merge
    apply total_zero
    intro c hc
    have hr : Code.rank c ≤ L := by
      cases c with
      | none => simp [Code.rank]
      | some a' =>
        simp only [padded, List.mem_cons, List.mem_map, List.mem_range] at hc
        simp only [Code.rank]
        rcases hc with hc | ⟨b, hb, e⟩
        · cases hc
        · cases e; omega
    have ne : g c ≠ some a := by
      intro e
      have := hg c
      rw [e] at this
      have : a + 1 ≤ Code.rank c := this
      omega
    simp [ne]
  rw [e, h0]

theorem prior_rank (a : Code) (j : Nat) (c : Option Nat) :
    Code.rank (a.prior j c) ≤ Code.rank c := by
  unfold Code.prior
  rw [Code.rank_letter]
  exact a.block_le j _

theorem letters_menu (u : Family) : u.menu.d.letters = List.range (cap u.k - 1) := rfl
theorem letters_small (u : Family) (L : Nat) : (u.menuAt (L+1)).d.letters = List.range L := by
  show List.range (L+1-1) = List.range L
  simp

/-- The sample of the menu with alphabet `cap k - 1` equals that of the menu
with alphabet `L`, when all laws vanish from letter `L` on. -/
theorem sample_small (u : Family) {L : Nat} (hL : L + 1 ≤ cap u.k) (h : Rat → Rat)
    (h0 : h 0 = 0) (p : Point) (z : ∀ i a, L ≤ a → p.law i a = 0) :
    u.menu.d.sample h p = (u.menuAt (L+1)).d.sample h p := by
  have hM : L ≤ cap u.k - 1 := by omega
  have fin : ∀ i, u.menu.d.finalH h p i = (u.menuAt (L+1)).d.finalH h p i := by
    intro i
    unfold Design.finalH
    rw [letters_menu, letters_small]
    exact partition_cut hM id (fun c => Nat.le_refl _) h h0 _ (z i)
  have pri : ∀ j i, u.menu.d.priorH h p j i = (u.menuAt (L+1)).d.priorH h p j i := by
    intro j i
    unfold Design.priorH
    split
    · rfl
    · rw [letters_menu, letters_small]
      exact partition_cut hM _ (prior_rank _ j) h h0 _ (z i)
  have ch : ∀ j, u.menu.d.charge h p j = (u.menuAt (L+1)).d.charge h p j := by
    intro j
    unfold Design.charge Design.suffixH
    simp only [fin, pri]
    rfl
  unfold Design.sample
  have e : u.menu.d.charge h p = (u.menuAt (L+1)).d.charge h p := funext ch
  rw [e]
  rfl

/-! ## 2. The domain over the huge alphabet -/

theorem domain_of (u : Family) {L : Nat} (hL : L + 1 ≤ cap u.k) (p : Point)
    (hw : Law (List.range u.slots.length) p.w)
    (hpos : ∀ i a, 0 ≤ p.law i a)
    (htot : ∀ i < u.slots.length, total (List.range L) (p.law i) ≤ 1)
    (hz : ∀ i < u.slots.length, ∀ a, (u.entry i).last ≤ a → p.law i a = 0)
    (hlast : ∀ t ∈ u.types, t.last ≤ L)
    (hout : ∀ i, u.slots.length ≤ i → p.law i = fun _ => 0) : u.menu.Domain p := by
  refine ⟨hw, fun i hi => ?_, fun i hi => hout i (by simpa [Family.menu, Family.menuAt] using hi)⟩
  have hi' : i < u.slots.length := List.mem_range.mp hi
  have hl := hlast _ (u.entry_mem i hi')
  have z : ∀ a, L ≤ a → p.law i a = 0 := fun a ha => hz i hi' a (by omega)
  refine ⟨⟨fun a _ => hpos i a, ?_, fun a ha => z a ?_⟩, ?_⟩
  · rw [letters_menu, total_range (by omega) _ z]; exact htot i hi'
  · rw [letters_menu, List.mem_range] at ha; omega
  · simp only [Menu.allowed, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro a _
    by_cases ha : a < (u.entry i).last
    · exact .inl (by simp [Family.menu, Family.menuAt, ha])
    · exact .inr (hz i hi' a (by omega))

/-! ## 3. Rational bounds for the atoms -/

theorem series_one (n : Nat) : series 1 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (1:Rat) - 1 = 0 := by grind
    rw [series, ih, e, Rat.pow_succ, Rat.mul_zero, Rat.div_def,
      Rat.zero_mul, Rat.zero_add]

theorem atom_zero (n : Nat) : atom n 0 = 0 := by
  simp only [atom, Rat.zero_mul, Rat.div_def]

theorem atom_one (n : Nat) : atom n 1 = 0 := by
  simp only [atom, series_one, Rat.mul_zero, Rat.div_def, Rat.zero_mul]

/-- One mass with a certified lower bound `lo` and upper bound `hi` of
`-x log₂ x`, in the exponent form of `Bit.Lower` and `Bit.Upper`. -/
structure Leaf where
  x : Rat
  lo : Rat
  lp : Nat
  lq : Nat
  hi : Rat
  hp : Nat
  hq : Nat

def Leaf.ok (e : Leaf) : Bool :=
  decide (0 ≤ e.x) && decide (e.x ≤ 1) &&
  decide (0 < e.lp) && decide (e.lo * e.lp * (Bit.point e.x).d < e.lq) &&
  decide ((Bit.point e.x).p ^ e.lp ≤ (1/2:Rat)^e.lq) &&
  decide (0 < e.hp) && decide ((e.hq:Rat) < e.hi * e.hp * (Bit.point e.x).d) &&
  decide ((1/2:Rat)^e.hq ≤ (Bit.point e.x).p ^ e.hp)

/-! ## 4. Monotonicity of the sample in the atom function -/

section Mono
variable (M : Menu) (p : Point)

theorem longest_le (W : Nat → Rat) (es : List (List Nat)) (U : Rat) (h0 : 0 ≤ U)
    (h : ∀ e ∈ es, total e W ≤ U) : longest W es ≤ U := by
  induction es with
  | nil => exact h0
  | cons e es ih =>
    have a := h e (by simp)
    have b := ih (fun e' he => h e' (by simp [he]))
    simp only [longest]
    rw [show ∀ x y : Rat, max x y = if x ≤ y then y else x from fun _ _ => rfl]
    split <;> grind
end Mono

/-! ## 5. Potentials for cups and caps -/

/-- A pair potential: every chain of sign `s` starting with x < y costs at
most `φ x y`, and `φ` is at most `U`. -/
structure Pot (a : Code) (s : Bool) (W : Nat → Rat) (φ : Nat → Nat → Rat) (U : Rat) : Prop where
  nonneg : 0 ≤ U
  base : ∀ y < a.last+1, ∀ x < y, W (a.edge x y) ≤ φ x y
  step : ∀ z < a.last+1, ∀ y < z, ∀ x < y, a.sign x y z = s → W (a.edge x y) + φ y z ≤ φ x y
  top : ∀ y < a.last+1, ∀ x < y, φ x y ≤ U

theorem Pot.chain {a : Code} {s : Bool} {W : Nat → Rat} {φ : Nat → Nat → Rat} {U : Rat}
    (h : Pot a s W φ U) (rest : List Nat) : ∀ x y,
    (x :: y :: rest).Pairwise (· < ·) → (∀ z ∈ x :: y :: rest, z < a.last+1) →
    a.turns s (x :: y :: rest) = true → total (a.charges (x :: y :: rest)) W ≤ φ x y := by
  induction rest with
  | nil =>
    intro x y hp hb _
    have xy : x < y := List.rel_of_pairwise_cons hp (by simp)
    show W (a.edge x y) + 0 ≤ φ x y
    rw [Rat.add_zero]
    exact h.base y (hb y (by simp)) x xy
  | cons z rest ih =>
    intro x y hp hb ht
    have xy : x < y := List.rel_of_pairwise_cons hp (by simp)
    have yz : y < z := List.rel_of_pairwise_cons (List.Pairwise.of_cons hp) (by simp)
    simp only [Code.turns, Bool.and_eq_true, beq_iff_eq] at ht
    have e := ih y z (List.Pairwise.of_cons hp) (fun w hw => hb w (by simp_all)) ht.2
    have st := h.step z (hb z (by simp)) y yz x xy ht.1
    show W (a.edge x y) + total (a.charges (y :: z :: rest)) W ≤ φ x y
    exact Rat.le_trans (add_le_add' Rat.le_refl e) st

theorem Pot.runs {a : Code} {s : Bool} {W : Nat → Rat} {φ : Nat → Nat → Rat} {U : Rat}
    (h : Pot a s W φ U) : longest W (a.runs s) ≤ U := by
  apply longest_le _ _ _ h.nonneg
  intro e he
  obtain ⟨xs, sub, tu, rfl⟩ := (a.mem_runs s e).mp he
  have pw := List.Pairwise.sublist sub List.pairwise_lt_range
  have bd : ∀ z ∈ xs, z < a.last+1 := fun z hz => List.mem_range.mp (sub.subset hz)
  match xs, pw, bd, tu with
  | [], _, _, _ => exact h.nonneg
  | [_], _, _, _ => exact h.nonneg
  | x :: y :: rest, pw, bd, tu =>
    have xy : x < y := List.rel_of_pairwise_cons pw (by simp)
    exact Rat.le_trans (h.chain rest x y pw bd tu) (h.top y (bd y (by simp)) x xy)

theorem cost_of_pots {a : Code} {W : Nat → Rat} {φ ψ : Nat → Nat → Rat} {U V : Rat}
    (cups : Pot a true W φ U) (caps : Pot a false W ψ V) : a.chains.cost W ≤ U + V :=
  add_le_add' cups.runs caps.runs

end Half
