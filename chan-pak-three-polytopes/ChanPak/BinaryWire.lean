module

public import ChanPak.Stream

@[expose] public section


/-!
A fixed, lossless 13-bit code for each dense-output symbol. The first bit
is true for a header. The remaining six pairs occur in body order, false
row before true row. A right-hand side is written low bit first, whereas
a column records the positive flag followed by the negative flag.
-/
namespace ChanPak.Wire

def rhsBits (a : Fin 4) : Bool × Bool := (decide (a.val % 2 = 1), decide (2 ≤ a.val))

def payload (g : Bundle (Bool × Bool)) : List Bool :=
  [(g 0 false).1, (g 0 false).2, (g 0 true).1, (g 0 true).2,
   (g 1 false).1, (g 1 false).2, (g 1 true).1, (g 1 true).2,
   (g 2 false).1, (g 2 false).2, (g 2 true).1, (g 2 true).2]

def bits : Dst → List Bool
  | .inl f => true :: payload (fun k l => rhsBits (f k l))
  | .inr g => false :: payload g

theorem bits_length (d : Dst) : (bits d).length = 13 := by cases d <;> rfl

theorem payload_injective : Function.Injective payload := by
  intro g h e
  simp only [payload,List.cons.injEq] at e
  funext k l
  fin_cases k <;> cases l <;> apply Prod.ext <;> tauto

theorem bits_injective : Function.Injective bits := by
  have hr : Function.Injective rhsBits := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rintro (a|a) (b|b) e
  · have h := payload_injective (List.cons.inj e).2
    exact congrArg Sum.inl (funext fun i => funext fun l => hr (congrFun (congrFun h i) l))
  · cases (List.cons.inj e).1
  · cases (List.cons.inj e).1
  · exact congrArg Sum.inr (payload_injective (List.cons.inj e).2)

private theorem flat_fixed {α β : Type} (f : α → List β) (hf : Function.Injective f)
    (d : ℕ) (hd : 0 < d) (hl : ∀ a, (f a).length = d) :
    Function.Injective (fun L : List α => L.flatMap f) := by
  intro L
  induction L with
  | nil =>
    rintro (_|⟨b,t⟩) h
    · rfl
    · have e : f b ++ t.flatMap f = [] := h.symm
      have := congrArg List.length e
      simp only [List.length_append, hl, List.length_nil] at this
      omega
  | cons a s ih =>
    rintro (_|⟨b,t⟩) h
    · have e : f a ++ s.flatMap f = [] := h
      have := congrArg List.length e
      simp only [List.length_append, hl, List.length_nil] at this
      omega
    · obtain ⟨e,g⟩ := List.append_inj (s₁ := f a) (s₂ := f b)
        (t₁ := s.flatMap f) (t₂ := t.flatMap f) h ((hl a).trans (hl b).symm)
      rw [hf e,ih g]

theorem flatMap_bits_injective : Function.Injective (fun L : List Dst => L.flatMap bits) :=
  flat_fixed bits bits_injective 13 (by decide) bits_length

variable {n m : ℕ}

/-- Recover either signed coordinate of a row from its column flags. -/
def readColumn (flags : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? flags

theorem readColumn_bit (a : Option (Fin n)) : readColumn (bit a) = a := by
  unfold readColumn
  cases h : (List.finRange n).find? (bit a) with
  | none =>
    cases a with
    | none => rfl
    | some j => exact False.elim ((List.find?_eq_none.mp h) j (List.mem_finRange j)
        (by simp [bit]))
  | some i =>
    have hi := List.find?_some h
    exact (of_decide_eq_true hi).symm

theorem bit_injective : Function.Injective (bit (n := n)) := by
  exact Function.LeftInverse.injective (g := readColumn) readColumn_bit

theorem outputRow_injective : Function.Injective (outputRow (n := n)) := by
  intro a b e
  obtain ⟨h,q⟩ := List.cons.inj e
  have t := Sum.inl.inj h
  have s := List.ofFn_injective q
  funext k l
  have he (j : Fin n) := congrFun (congrFun (Sum.inr.inj (congrFun s j)) k) l
  have hp : (a k l).pos = (b k l).pos :=
    bit_injective (funext fun j => congrArg Prod.fst (he j))
  have hn : (a k l).neg = (b k l).neg :=
    bit_injective (funext fun j => congrArg Prod.snd (he j))
  have hr : (a k l).rhs = (b k l).rhs := congrFun (congrFun t k) l
  change Row.mk (a k l).pos (a k l).neg (a k l).rhs = _
  rw [hp,hn,hr]

theorem encode_injective : Function.Injective (encode (n := n)) :=
  flat_fixed outputRow outputRow_injective (n+1) (Nat.succ_pos _) fun a => by simp [outputRow]

theorem header_count (T : Out n) : ((encode T).filter Sum.isLeft).length = T.length := by
  have one (a : Bundle (Row n)) : ((outputRow a).filter Sum.isLeft).length = 1 := by
    unfold outputRow
    rw [List.filter_cons_of_pos (by rfl),List.filter_eq_nil_iff.mpr ?_]
    · rfl
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    simp
  induction T with
  | nil => rfl
  | cons a s ih =>
    change ((outputRow a ++ encode s).filter Sum.isLeft).length = s.length+1
    rw [List.filter_append,List.length_append,one,ih,add_comm]

theorem encode_length (T : Out n) : (encode T).length = T.length * (n+1) := by
  induction T with
  | nil => simp [encode]
  | cons a s ih =>
    change (outputRow a ++ encode s).length = (s.length+1) * (n+1)
    rw [List.length_append,ih,add_mul,one_mul,add_comm]
    simp [outputRow]

theorem dimension_eq {T : Out n} {S : Out m} (ht : promise T) (h : encode T = encode S) :
    n = m := by
  have hp : 0 < T.length := by
    apply List.length_pos_iff.mpr
    intro he
    have hn := ht.2.2.2.1
    rw [he] at hn
    exact hn (by ext; simp [poly])
  have hc := header_count T
  rw [h,header_count] at hc
  have hl := encode_length T
  rw [h,encode_length,hc] at hl
  exact (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp hl)).symm

def binaryAF : Set (List Bool) :=
  {s | ∃ n : ℕ, ∃ T : Out n, promise T ∧ (encode T).flatMap bits = s ∧ equalAF T}

theorem decides_binaryAF : DecidesBits bits binaryAF := by
  intro n T ht
  constructor
  · rintro ⟨m,S,_,h,hs⟩
    have e : encode T = encode S := flatMap_bits_injective h.symm
    obtain rfl := dimension_eq ht e
    exact encode_injective e ▸ hs
  · exact fun h => ⟨n,T,ht,rfl,h⟩

end ChanPak.Wire
