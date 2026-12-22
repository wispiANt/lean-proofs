module

public import EH26.EnumUniform

/-! On a subinterval, linear forms vanishing on any smaller interval
already vanish everywhere. No regularity assumption on H is needed
for this dense-open statement. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {k d : Nat} {H : R → Matrix R k d → Prop} {l : Block k d}

def weight {n : Nat} (q : Matrix R 1 n) (j : Nat) :=
  if h : j < n then q 0 ⟨j,h⟩ else 0

def dot (m : Matrix R k d) (l : Block k d) (q : Matrix R 1 l.length) : Nat → R
  | 0 => 0
  | n+1 => dot m l q n + weight q n * pick m l 0 n

def Vanish (H : R → Matrix R k d → Prop) (l : Block k d) (t : R) (q : Matrix R 1 l.length) :=
  ∀ m, H t m → dot m l q l.length = 0

def subWeight {n : Nat} (p q : Matrix R 1 n) (c : R) : Matrix R 1 n :=
  fun i j => q i j - c * p i j

theorem dot_sub (m : Matrix R k d) (l : Block k d) (p q : Matrix R 1 l.length)
    (c : R) (n : Nat) :
    dot m l (subWeight p q c) n = dot m l q n - c * dot m l p n := by
  induction n with
  | zero => rw [dot,dot,dot]; grind
  | succ n ih =>
    rw [dot,dot,dot,ih]
    simp only [weight,subWeight]
    split <;> grind

theorem dot_zero (m : Matrix R k d) (l : Block k d) (q : Matrix R 1 l.length)
    (e : ∀ i, q 0 i = 0) (n : Nat) : dot m l q n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,ih]; simp only [weight,e]; split <;> grind

def HoldsOn (a b : R) (p : R → Prop) := ∀ t, a < t → t < b → p t

def Somewhere (a b : R) (p : R → Prop) :=
  ∃ c d, a < c ∧ c < d ∧ d < b ∧ HoldsOn c d p

theorem inner {a b : R} (h : a < b) : ∃ c d, a < c ∧ c < d ∧ d < b := by
  obtain ⟨c,l,t⟩ := P.between h
  obtain ⟨d,s,r⟩ := P.between t
  exact ⟨c,d,l,s,r⟩

def Constant (H : R → Matrix R k d → Prop) (l : Block k d) (a b : R)
    (q : Matrix R 1 l.length) :=
  Somewhere a b (fun t => Vanish H l t q) → HoldsOn a b (fun t => Vanish H l t q)

def Regular (H : R → Matrix R k d → Prop) (l : Block k d) (t : R) :=
  ∃ a b, a < t ∧ t < b ∧ ∀ q, Constant H l a b q

theorem stabilize (H : R → Matrix R k d → Prop) (l : Block k d)
    (slots : List (Fin l.length)) {a b : R} (h : a < b) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ ∀ q : Matrix R 1 l.length,
      (∀ i, i ∉ slots → q 0 i = 0) → Constant H l u v q := by
  induction e : slots.length using Nat.strongRecOn generalizing slots a b with
  | ind n ih =>
    by_cases bad : ∃ p : Matrix R 1 l.length, (∀ i, i ∉ slots → p 0 i = 0) ∧
        (∃ i, p 0 i ≠ 0) ∧ Somewhere a b (fun t => Vanish H l t p)
    · obtain ⟨p,sp,⟨j,hj⟩,c,d,ac,cd,db,g⟩ := bad
      let rest := slots.filter (· != j)
      have len : rest.length < n := by
        rw [← e]
        have aux (s : List (Fin l.length)) (m : j ∈ s) : (s.filter (· != j)).length < s.length := by
          induction s with
          | nil => contradiction
          | cons x s is =>
            rw [List.filter_cons,List.length_cons]
            split
            · rw [List.length_cons]; exact Nat.succ_lt_succ (is (by grind))
            · exact Nat.lt_succ_of_le (List.length_filter_le ..)
        exact aux _ (Classical.byContradiction (fun m => hj (sp j m)))
      obtain ⟨u,v,cu,uv,vd,w⟩ := ih _ len rest cd rfl
      refine ⟨u,v,lt_trans ac cu,uv,lt_trans vd db,?_⟩
      intro q sq z
      let r := q 0 j / p 0 j
      have rp := Flags.ratio_mul (q 0 j) (p 0 j) hj
      have sr : ∀ i, i ∉ rest → subWeight p q r 0 i = 0 := by
        intro i h
        by_cases k : i = j
        · subst i; unfold subWeight r; rw [rp]; grind
        · have t : i ∉ slots := fun o => h (List.mem_filter.mpr ⟨o,by simp [k]⟩)
          unfold subWeight; rw [sq i t,sp i t]; grind
      have localEq (t : R) (ut : u < t) (tv : t < v) :
          Vanish H l t (subWeight p q r) ↔ Vanish H l t q := by
        have y := g t (lt_trans cu ut) (lt_trans tv vd)
        exact forall_congr' fun m => imp_congr_right fun hm => by
          rw [dot_sub,y m hm]; grind
      have s : Somewhere u v (fun t => Vanish H l t (subWeight p q r)) := by
        obtain ⟨i,j,x,y,z,o⟩ := z
        exact ⟨i,j,x,y,z,fun t it tj =>
          (localEq t (lt_trans x it) (lt_trans tj z)).mpr (o t it tj)⟩
      exact fun t ut tv => (localEq t ut tv).mp (w _ sr s t ut tv)
    · obtain ⟨u,v,au,uv,vb⟩ := inner h
      refine ⟨u,v,au,uv,vb,?_⟩
      intro q sq s
      have z : ∀ i, q 0 i = 0 := by
        intro i; apply Classical.byContradiction; intro m
        obtain ⟨r,t,ur,rt,tv,y⟩ := s
        exact bad ⟨q,sq,⟨i,m⟩,r,t,lt_trans au ur,rt,lt_trans tv vb,y⟩
      exact fun _ _ _ m _ => dot_zero m l q z _

theorem dense_regular (H : R → Matrix R k d → Prop) (l : Block k d) {a b : R} (h : a < b) :
    ∃ t, a < t ∧ t < b ∧ Regular H l t := by
  obtain ⟨u,v,x,y,z,r⟩ := stabilize H l (List.finRange _) h
  obtain ⟨t,g,w⟩ := P.between y
  exact ⟨t,lt_trans x g,lt_trans w z,u,v,g,w,fun q =>
    r q (fun i m => (m (all_fin i)).elim)⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
