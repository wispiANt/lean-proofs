module

public import Bajnok.Lifts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bajnok
open Finset
open scoped Pointwise
abbrev Grid := Finset (ℕ × ℕ)

def box (N h : ℕ) : Grid := range N ×ˢ range h

@[simp] lemma box_mem {p : ℕ × ℕ} {N h : ℕ} :
    p ∈ box N h ↔ p.1 < N ∧ p.2 < h := by simp [box]

@[simp] lemma box_size (N h : ℕ) : (box N h).card = N*h := by simp [box]

def pack (N : ℕ) (p : ℕ × ℕ) := p.1 + N*p.2

lemma pack_lt {p : ℕ × ℕ} {N h : ℕ} (hp : p ∈ box N h) : pack N p < N*h := by
  obtain ⟨a,b⟩ := box_mem.mp hp
  unfold pack
  nlinarith

lemma pack_inj {p q : ℕ × ℕ} {N : ℕ} (a : p.1 < N) (b : q.1 < N)
    (e : pack N p = pack N q) : p = q := by
  unfold pack at e
  have h : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with l|l|l
    · nlinarith
    · exact l
    · nlinarith
  rw [h] at e
  exact Prod.ext (Nat.add_right_cancel e) h

variable {n : ℕ} {N h : ℕ}

def embed (n N : ℕ) (p : ℕ × ℕ) : ZMod n := pack N p

lemma embed_size (e : n = N*h) {A : Grid} (ha : A ⊆ box N h) :
    (A.image (embed n N)).card = A.card := by
  apply card_image_of_injOn
  intro p hp q hq eq
  have bp := ha hp
  have bq := ha hq
  apply pack_inj (box_mem.mp bp).1 (box_mem.mp bq).1
  change (pack N p : ZMod n) = (pack N q : ZMod n) at eq
  have := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (e.symm ▸ pack_lt bp : pack N p < n),
    ZMod.val_natCast_of_lt (e.symm ▸ pack_lt bq : pack N q < n)] at this

def combine (h : ℕ) (p q : ℕ × ℕ) := (p.1+q.1,(p.2+q.2)%h)

lemma embed_add (e : n = N*h) (p q : ℕ × ℕ) :
    embed n N (combine h p q) = embed n N p + embed n N q := by
  have zero : (N : ZMod n) * h = 0 := by rw [← Nat.cast_mul,← e,ZMod.natCast_self]
  have aux (a : ℕ) : (N : ZMod n) * ↑(a%h) = (N : ZMod n) * a := by
    have eq := congrArg (fun x : ℕ => (N : ZMod n) * x) (Nat.mod_add_div a h)
    simp only [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,zero,zero_mul,add_zero] at eq
    exact eq
  simp only [embed,pack,combine,Nat.cast_add,Nat.cast_mul,aux]
  ring

lemma grid_upper (e : n = N*h) {A S : Grid} (ha : A ⊆ box N h)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → combine h p q ∈ S) :
    ∃ X : Finset (ZMod n), X.card = A.card ∧ (wedge X X).card ≤ S.card := by
  refine ⟨_,embed_size e ha,le_trans (card_le_card ?_) (card_image_le (s := S) (f := embed n N))⟩
  intro z hz
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := mem_wedge.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,hs p hp q hq (mt (congrArg _) ne),embed_add e p q⟩

def Upper (n m b : ℕ) := ∃ X : Finset (ZMod n), X.card = m ∧ (wedge X X).card ≤ b

variable {m k : ℕ}

lemma interval_upper (lo : 3 ≤ m) (hi : m ≤ n) : Upper n m (2*m-3) := by
  let S := Icc 1 (2*m-3) ×ˢ range 1
  have ha : box m 1 ⊆ box n 1 := by
    simp only [subset_iff,box_mem]; grind
  have h := grid_upper (n := n) (N := n) (h := 1) (by simp) (S := S) ha
  simp only [box_size,mul_one, S,card_product,card_range,Nat.card_Icc] at h
  apply h
  intro p hp q hq ne
  simp only [box_mem] at hp hq
  have : p.1 ≠ q.1 := fun eq => ne (Prod.ext eq (by omega))
  simp [combine]
  omega

lemma divisor_upper (e : n = N*h) (pos : 0 < h) (hi : m ≤ n)
    (covering : m ≤ (k+1)*h) : ∃ X : Finset (ZMod n), X.card = m ∧
      (X+X).card ≤ (2*k+1)*h := by
  have cap : m ≤ (box (min N (k+1)) h).card := by
    rw [box_size,min_def]
    split <;> omega
  obtain ⟨A,ha,size⟩ := exists_subset_card_eq cap
  have sub : A ⊆ box N h := by
    intro p hp
    have := box_mem.mp (ha hp)
    rw [box_mem]; omega
  refine ⟨_,(embed_size e sub).trans size,?_⟩
  have sums : A.image (embed n N) + A.image (embed n N) ⊆
      (box (2*k+1) h).image (embed n N) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have bp := box_mem.mp (ha hp)
    have bq := box_mem.mp (ha hq)
    exact mem_image.mpr ⟨_,box_mem.mpr ⟨show p.1 + q.1 < 2*k+1 by omega,
      Nat.mod_lt _ pos⟩,embed_add e p q⟩
  exact (card_le_card sums).trans (card_image_le.trans (box_size _ _).le)

lemma two_upper (e : n = N*2) (hi : m ≤ n) (lo : 3 ≤ m) (hm : m = (k+1)*2) :
    Upper n m (2*m-4) := by
  let D : Grid := {(0,0),(2*k,0)}
  have hd : D ⊆ box (2*k+1) 2 := by simp [D,insert_subset_iff]
  have c : D.card = 2 := card_pair (by intro he; have := congrArg Prod.fst he; simp at this; omega)
  have ha : box (k+1) 2 ⊆ box N 2 := by
    simp only [subset_iff,box_mem]; grind
  have h := grid_upper e ha (S := box (2*k+1) 2 \ D)
  rw [card_sdiff_of_subset hd,c,box_size,box_size,← hm,
    show (2*k+1)*2-2 = 2*m-4 by omega] at h
  apply h
  intro p hp q hq ne
  simp only [box_mem] at hp hq
  have diff : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he; exact ne (Prod.ext he.1 he.2)
  simp [combine,D]
  omega

/-- A partial zeroth coset and k full cosets. No assumption on overlap
among the sum cosets is required. -/
lemma partial_upper (e : n = N*h) (pos : 0 < h) (hk : k < N)
    {P : Finset ℕ} (hp : P ⊆ range h) (size : P.card + k*h = m)
    (u : ℕ) (hu : 0 < u) (lt : u < h)
    (avoid : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x+y)%h ≠ 0 ∧ (x+y)%h ≠ u) :
    Upper n m ((2*k+1)*h-2) := by
  let A : Grid := ({0} ×ˢ P) ∪ (Icc 1 k ×ˢ range h)
  have mem (p) : p ∈ A ↔ p.1 = 0 ∧ p.2 ∈ P ∨
      (1 ≤ p.1 ∧ p.1 ≤ k) ∧ p.2 < h := by simp only [A,mem_union,mem_product,mem_singleton,mem_Icc,mem_range]
  have ca : A.card = m := by
    unfold A
    rw [card_union_of_disjoint]
    · simpa [Nat.card_Icc] using size
    · simp [disjoint_left]
  have ha : A ⊆ box N h := by
    intro p hpa
    rw [box_mem]
    rcases (mem p).mp hpa with ⟨a,b⟩ | l
    · exact ⟨by omega,mem_range.mp (hp b)⟩
    · omega
  let D : Grid := {(0,0),(0,u)}
  have hd : D ⊆ box (2*k+1) h := by simp [D,insert_subset_iff,pos,lt]
  have c : D.card = 2 := card_pair (by simp [hu.ne])
  have h' := grid_upper e ha (S := box (2*k+1) h \ D)
  rw [card_sdiff_of_subset hd,c,box_size,ca] at h'
  apply h'
  intro p hp' q hq' ne
  have a := (mem p).mp hp'
  have b := (mem q).mp hq'
  apply mem_sdiff.mpr
  refine ⟨box_mem.mpr ⟨show p.1+q.1 < 2*k+1 by omega,Nat.mod_lt _ pos⟩,?_⟩
  simp only [D,combine,mem_insert,mem_singleton,Prod.mk.injEq]
  intro l
  have eq : p.1 = q.1 := by omega
  have := avoid p.2 (a.resolve_right (by omega)).2 q.2 (b.resolve_right (by omega)).2 (fun he => ne (Prod.ext eq he))
  omega
end Bajnok
