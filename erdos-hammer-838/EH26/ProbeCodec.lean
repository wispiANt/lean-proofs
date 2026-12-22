module

public import EH26.AssembleCover
public import EH26.AssembleDecoder
public import EH26.TranslateInterpreter

/-! Effective enumeration of every book of assertions, including
arbitrary first-order quantifiers in the assertions. -/

@[expose] public section
namespace EH26.Probe
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni.R.Enum.Code

def term : Nat → Nat → Term
  | 0, _ => .int 0
  | k+1, i =>
    let p := (split i).2
    match (split i).1 with
    | 0 => .int (Codec.integer.atIndex p)
    | 1 => .var (split p).1 (split (split p).2).1 (split (split p).2).2
    | 2 => .add (term k (split p).1) (term k (split p).2)
    | _ => .mul (term k (split p).1) (term k (split p).2)

theorem term_full (x : Term) : ∃ n, ∀ k ≥ n, ∃ i, term k i = x := by
  induction x with
  | int a =>
    obtain ⟨i,t⟩ := Codec.integer.full a
    refine ⟨1,fun k h => ⟨join 0 i,?_⟩⟩
    cases k with
    | zero => omega
    | succ k => simp [term,split_join,t]
  | var d r c =>
    refine ⟨1,fun k h => ⟨join 1 (join d (join r c)),?_⟩⟩
    cases k with
    | zero => omega
    | succ k => simp [term,split_join]
  | add a b ha hb | mul a b ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n+1,?_⟩
    rintro (_|k) hk
    · omega
    obtain ⟨i,hi⟩ := hm k (by omega)
    obtain ⟨j,hj⟩ := hn k (by omega)
    first
    | refine ⟨join 2 (join i j),?_⟩; simp [term,split_join,hi,hj]; done
    | exact ⟨join 3 (join i j),by simp [term,split_join,hi,hj]⟩

def terms : Codec Term where
  atIndex i := term (split i).1 (split i).2
  full x := by
    obtain ⟨m,h⟩ := term_full x
    obtain ⟨i,g⟩ := h m (Nat.le_refl _)
    exact ⟨join m i,by simp [split_join,g]⟩

def form : Nat → Nat → Sentence
  | 0, _ => .truth true
  | k+1, i =>
    let p := (split i).2
    match (split i).1 with
    | 0 => .truth (p == 0)
    | 1 => .equal (terms.atIndex (split p).1) (terms.atIndex (split p).2)
    | 2 => .less (terms.atIndex (split p).1) (terms.atIndex (split p).2)
    | 3 => .neg (form k p)
    | 4 => .both (form k (split p).1) (form k (split p).2)
    | _ => .ex (split p).1 (split (split p).2).1 (form k (split (split p).2).2)

theorem form_full (q : Sentence) : ∃ n, ∀ k ≥ n, ∃ i, form k i = q := by
  induction q with
  | truth b =>
    refine ⟨1,fun k h => ⟨join 0 (if b then 0 else 1),?_⟩⟩
    cases k with
    | zero => omega
    | succ k => cases b <;> simp [form,split_join]
  | equal a b | less a b =>
    obtain ⟨i,hi⟩ := terms.full a
    obtain ⟨j,hj⟩ := terms.full b
    refine ⟨1,?_⟩
    rintro (_|k) hk
    · omega
    first
    | refine ⟨join 1 (join i j),?_⟩; simp [form,split_join,hi,hj]; done
    | exact ⟨join 2 (join i j),by simp [form,split_join,hi,hj]⟩
  | neg p hp =>
    obtain ⟨m,h⟩ := hp
    refine ⟨m+1,?_⟩
    rintro (_|k) hk
    · omega
    obtain ⟨i,g⟩ := h k (by omega)
    exact ⟨join 3 i,by simp [form,split_join,g]⟩
  | both a b ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n+1,?_⟩
    rintro (_|k) hk
    · omega
    obtain ⟨i,hi⟩ := hm k (by omega)
    obtain ⟨j,hj⟩ := hn k (by omega)
    exact ⟨join 4 (join i j),by simp [form,split_join,hi,hj]⟩
  | ex r c p hp =>
    obtain ⟨m,h⟩ := hp
    refine ⟨m+1,?_⟩
    rintro (_|k) hk
    · omega
    obtain ⟨i,g⟩ := h k (by omega)
    exact ⟨join 5 (join r (join c i)),by simp [form,split_join,g]⟩

def forms : Codec Sentence where
  atIndex i := form (split i).1 (split i).2
  full x := by
    obtain ⟨m,h⟩ := form_full x
    obtain ⟨i,g⟩ := h m (Nat.le_refl _)
    exact ⟨join m i,by simp [split_join,g]⟩

end EH26.Probe
