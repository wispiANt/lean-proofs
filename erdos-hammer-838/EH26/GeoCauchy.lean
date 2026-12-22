module

public import EH26.GeoConvex

/-!
A real point is presented by rational Cauchy sequences. Strict positivity
means a fixed positive rational lower margin eventually. No comparison
of representatives by pointwise decidable equality is needed.
-/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane

def Eventually (P : Nat → Prop) := ∃ N, ∀ n ≥ N, P n

def Cauchy (a : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i ≥ N, ∀ j ≥ N, a i - a j < ε

def Pos (a : Nat → Rat) := ∃ δ : Rat, 0 < δ ∧ Eventually (fun n => δ ≤ a n)

variable {P Q : Nat → Prop} {a b : Nat → Rat}

theorem Eventually.mono (e : Eventually P) (h : ∀ n, P n → Q n) : Eventually Q := by
  obtain ⟨N,t⟩ := e
  exact ⟨N,fun n hn => h n (t n hn)⟩

theorem Eventually.and (e : Eventually P) (f : Eventually Q) :
    Eventually (fun n => P n ∧ Q n) := by
  obtain ⟨N,t⟩ := e
  obtain ⟨M,u⟩ := f
  exact ⟨N+M,fun n hn => ⟨t n (by omega),u n (by omega)⟩⟩

theorem Eventually.some (e : Eventually P) : ∃ n, P n := by
  obtain ⟨N,t⟩ := e
  exact ⟨N,t N (Nat.le_refl _)⟩

theorem finite {α : Type} (l : List α) {R : Nat → α → Prop}
    (h : ∀ x ∈ l, Eventually (fun n => R n x)) :
    Eventually (fun n => ∀ x ∈ l, R n x) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact (a.and b).mono fun n p => by simpa using p

theorem uniform {α : Type} (l : List α) (R : α → Nat → Rat) (U : α → Prop)
    (h : ∀ x ∈ l, U x → Pos (R x)) :
    ∃ δ : Rat, 0 < δ ∧ Eventually (fun n => ∀ x ∈ l, U x → δ ≤ R x n) := by
  induction l with
  | nil => exact ⟨1,by decide,0,by simp⟩
  | cons x l ih =>
    obtain ⟨d,p,t⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases u : U x
    · obtain ⟨c,q,w⟩ := h x List.mem_cons_self u
      refine ⟨if c < d then c else d,by grind,(w.and t).mono ?_⟩
      intro n hw y hy uy
      rcases List.mem_cons.mp hy with rfl|m
      · have := hw.1
        grind
      · have := hw.2 y m uy
        grind
    · refine ⟨d,p,t.mono ?_⟩
      intro n hn y hy uy
      exact hn y ((List.mem_cons.mp hy).resolve_left (fun e => u (e ▸ uy))) uy

theorem Pos.strict (e : Pos a) : Eventually fun n => 0 < a n := by
  obtain ⟨d,p,h⟩ := e
  exact h.mono fun n hn => by grind

theorem Pos.add (e : Pos a) (f : Pos b) : Pos (fun n => a n + b n) := by
  obtain ⟨d,p,h⟩ := e
  obtain ⟨c,q,k⟩ := f
  exact ⟨d+c,by grind,(h.and k).mono fun n hn => by grind⟩

theorem pos_const (x : Rat) : Pos (fun _ => x) ↔ 0 < x := by
  constructor
  · intro e
    obtain ⟨n,hn⟩ := e.strict.some
    exact hn
  · intro e
    exact ⟨x,e,0,fun _ _ => Rat.le_refl⟩

theorem Cauchy.const (x : Rat) : Cauchy (fun _ => x) := by
  intro ε h
  exact ⟨0,fun i _ j _ => by grind⟩

theorem Cauchy.sub (u : Cauchy a) (v : Cauchy b) : Cauchy (fun n => a n - b n) := by
  intro ε h
  have eq := Rat.div_mul_cancel (a:=ε) (show (2:Rat) ≠ 0 by decide)
  have hp : 0 < ε/2 := by grind
  obtain ⟨N,f⟩ := u _ hp
  obtain ⟨M,g⟩ := v _ hp
  refine ⟨N+M,?_⟩
  intro i hi j hj
  have p := f i (by omega) j (by omega)
  have q := g j (by omega) i (by omega)
  grind

theorem Cauchy.neg (u : Cauchy a) : Cauchy (fun n => -a n) := by
  rw [show (fun n => -a n) = (fun n => 0-a n) by funext n; grind]
  exact (Cauchy.const 0).sub u

theorem Cauchy.add (u : Cauchy a) (v : Cauchy b) : Cauchy (fun n => a n + b n) := by
  have e : (fun n => a n + b n) = (fun n => a n - -b n) := by funext n; grind
  rw [e]
  exact u.sub v.neg

theorem Cauchy.bound (e : Cauchy a) :
    ∃ M : Rat, 0 < M ∧ Eventually (fun n => -M < a n ∧ a n < M) := by
  obtain ⟨N,f⟩ := e 1 (by decide)
  refine ⟨(if a N < 0 then -a N else a N)+1,by split <;> grind,N,?_⟩
  intro n hn
  have u := f n hn N (Nat.le_refl _)
  have v := f N (Nat.le_refl _) n hn
  split <;> grind

structure Pt where
  atN : Nat → Point
  cx : Cauchy (fun n => (atN n).x)
  cy : Cauchy (fun n => (atN n).y)

def embed (p : Point) : Pt := ⟨fun _ => p,Cauchy.const _,Cauchy.const _⟩

def sample (n : Nat) (p : Pt) := p.atN n

def Left (p q : Pt) := Pos (fun n => (sample n q).x - (sample n p).x)

def Sign (d : Dir) (p q r : Pt) :=
  Pos (fun n => signed d (sample n p) (sample n q) (sample n r))

def Ordered (xs : List Pt) := xs.Pairwise Left

structure Valid (xs : List Pt) : Prop where
  order : Ordered xs
  general : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → b ≠ c → a ≠ c →
    Sign .cup a b c ∨ Sign .cap a b c

structure Stable (xs : List Pt) (n : Nat) : Prop where
  order : ∀ a ∈ xs, ∀ b ∈ xs, Left a b ↔ (sample n a).x < (sample n b).x
  sign : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d,
    Sign d a b c ↔ 0 < signed d (sample n a) (sample n b) (sample n c)

end EH26.Geo.RealPlane
