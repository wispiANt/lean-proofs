module

public import Friedgut212.Defs

@[expose] public section

/-! A negative answer to Problem 2.12 of arXiv:2207.13982: the proof.
The definitions are in `Friedgut212/Defs.lean` (verbatim those of `Challenge.lean`).
Edges are indexed by a finite type. Simplicity is proved as injectivity.
Colourings are total functions, tested only on edges inside the selected set. -/
open Finset Fintype Filter Asymptotics
open scoped BigOperators Topology
namespace Friedgut212
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
noncomputable section
variable {V E : Type}


lemma good_map {U : Type} (f : V ↪ U) (s : Finset V) (c : U → Bool) :
    Good (s.map f) c ↔ Good s (c ∘ f) := by
  simp [Good]

abbrev L := Bool ⊕ Fin 3
def a : L := .inl false
def b : L := .inl true
def z : L := .inr 0
def u : L := .inr 1
def w : L := .inr 2
def tile : Fin 9 → Finset L :=
  ![{a,b,u},{a,b,w},{a,z,u},{a,z,w},{a,u,w},{b,z,u},{b,z,w},{b,u,w},{z,u,w}]

lemma tileFacts :
    (∀ i, (tile i).card = 3 ∧ ∃ k, Sum.inr k ∈ tile i) ∧
    (∀ i j, tile i = tile j → i = j) ∧
    (∀ x, (univ.filter fun i => x ∈ tile i).card ≤ 6) ∧
    (∀ x y, x ≠ y → (univ.filter fun i => x ∈ tile i ∧ y ∈ tile i).card ≤ 3) := by
  decide +kernel

def paint (x y : Bool) (p : Fin 3 → Bool) : L → Bool :=
  Sum.elim (fun i => if i then y else x) p

lemma force : ∀ c : L → Bool, (∀ i, Good (tile i) c) → c a = c b := by
  unfold Good
  decide +kernel

lemma extendTile : ∀ (x y : Bool) (d : Option L), (d = none → x = y) →
    ∃ p : Fin 3 → Bool, ∀ i, (∀ v ∈ tile i, some v ≠ d) → Good (tile i) (paint x y p) := by
  unfold Good
  decide +kernel

abbrev C (t : ℕ) := Fin (t+1) ⊕ (Fin t × Fin 3)
abbrev J (t : ℕ) := Option (Fin t × Fin 9)
variable {t : ℕ}

def loc (i : Fin t) : L ↪ C t where
  toFun := Sum.elim (fun r => Sum.inl (if r then i.succ else i.castSucc))
    (fun k => Sum.inr (i,k))
  inj' := by
    rintro (_|k) (_|l) <;> simp
    rename_i x y
    cases x <;> cases y <;> simp [Fin.ext_iff]

def chain (t : ℕ) : J t → Finset (C t)
  | none => {.inl 0, .inl 1, .inl (Fin.last t)}
  | some (i,j) => (tile j).map (loc i)

lemma chain_bad (_ht : 2 ≤ t) : ¬ Colourable (chain t) (fun _ => True) := by
  rintro ⟨c,h⟩
  have step (i : Fin t) : c (.inl i.castSucc) = c (.inl i.succ) :=
    force (c ∘ loc i) (fun j => (good_map _ _ _).mp (h (some (i,j)) (by simp)))
  have eq (i : Fin (t+1)) : c (.inl i) = c (.inl 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i).symm.trans ih
  simpa [chain, Good, eq] using h none (by simp)

lemma cover (ht : 2 ≤ t) (d : C t) : ∃ i q, loc i q = d := by
  rcases d with x | ⟨i,k⟩
  · by_cases h : x.val < t
    · exact ⟨⟨x,h⟩, a, rfl⟩
    · refine ⟨⟨t-1,by omega⟩, b, congrArg Sum.inl (Fin.ext ?_)⟩
      change t - 1 + 1 = x.val
      omega
  · exact ⟨i,.inr k,rfl⟩

lemma chain_delete (ht : 2 ≤ t) (d : C t) :
    Colourable (chain t) (fun v => v ≠ d) := by
  obtain ⟨j,q,rfl⟩ := cover ht d
  let f (x : Fin (t+1)) := decide (j.val < x.val)
  have ex (i : Fin t) := extendTile (f i.castSucc) (f i.succ)
    (if i = j then some q else none) (by
      split
      · simp
      · intro
        simp [f, Fin.ext_iff] at *
        omega)
  choose p hp using ex
  let c : C t → Bool := Sum.elim f (fun x => p x.1 x.2)
  refine ⟨c, ?_⟩
  rintro (_|⟨i,k⟩) h
  · exact ⟨.inl 0, by simp [chain], .inl (Fin.last t), by simp [chain],
      by simp [c,f,j.isLt]⟩
  · rw [chain, good_map]
    have he : c ∘ loc i = paint (f i.castSucc) (f i.succ) (p i) := by
      funext v
      rcases v with (_|_) | l <;> rfl
    rw [he]
    apply hp
    intro v hv
    split
    · rename_i hij
      subst i
      exact fun e => h (loc j v) (mem_map.mpr ⟨v,hv,rfl⟩) (congrArg (loc j) (Option.some.inj e))
    · simp


lemma chain_uniform (ht : 2 ≤ t) (e : J t) : (chain t e).card = 3 := by
  rcases e with _|⟨i,k⟩
  · have hv : (1 : Fin (t+1)).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < t+1 by omega)]
    have h1 : (0 : Fin (t+1)) ≠ 1 := by intro h; rw [← h] at hv; simp at hv
    have h2 : (0 : Fin (t+1)) ≠ Fin.last t := by simp [Fin.ext_iff]; omega
    have h3 : (1 : Fin (t+1)) ≠ Fin.last t := by intro h; rw [h,Fin.val_last] at hv; omega
    simp [chain,h1,h2,h3]
  · exact (card_map _).trans (tileFacts.1 k).1

lemma private_mem (i : Fin t) (k : Fin 3) (e : J t) (h : Sum.inr (i,k) ∈ chain t e) :
    ∃ j, e = some (i,j) := by
  rcases e with _|⟨l,j⟩
  · simp [chain] at h
  obtain ⟨x,_,hx⟩ := mem_map.mp h
  rcases x with (_|_)|m <;> change _ = _ at hx
  · contradiction
  · contradiction
  change Sum.inr (l,m) = (Sum.inr (i,k) : C t) at hx
  simp at hx
  exact ⟨j,by rw [hx.1]⟩

lemma chain_simple (t : ℕ) : Function.Injective (chain t) := by
  have aux (i : Fin t) (j : Fin 9) (e : J t) (h : chain t (some (i,j)) = chain t e) :
      some (i,j) = e := by
    obtain ⟨k,hk⟩ := (tileFacts.1 j).2
    obtain ⟨l,rfl⟩ := private_mem i k e (by rw [← h]; exact mem_map.mpr ⟨.inr k,hk,rfl⟩)
    rw [chain,chain] at h
    rw [tileFacts.2.1 j l (Finset.map_injective _ h)]
  rintro (_|⟨i,j⟩) e h
  · rcases e with _|⟨i,j⟩
    · rfl
    exact (aux i j none h.symm).symm
  exact aux i j e h


lemma count_mono [Fintype E] {P Q : E → Prop} (h : ∀ e, P e → Q e) :
    countP P ≤ countP Q := by
  classical
  exact card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,h e (mem_filter.mp he).2⟩

lemma count_image [Fintype E] {I : Type} [Fintype I] (P : E → Prop) (f : I → E)
    (h : ∀ e, P e → ∃ i, f i = e) : countP P ≤ Fintype.card I := by
  classical
  refine le_trans (card_le_card (t := univ.image f) ?_) (card_image_le.trans (le_of_eq card_univ))
  intro e he
  obtain ⟨i,hi⟩ := h e (mem_filter.mp he).2
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

lemma chain_count (P : J t → Prop) (R : Fin t → Prop) (n : ℕ)
    (h : ∀ i k, P (some (i,k)) → R i)
    (hb : ∀ i, countP (fun k => P (some (i,k))) ≤ n) :
    countP P ≤ 1 + countP R * n := by
  classical
  have eq {A : Type} [Fintype A] (Q : A → Prop) :
      countP Q = ∑ x, if Q x then 1 else 0 := by simp [countP]
  rw [eq, Fintype.sum_option, Fintype.sum_prod_type, eq R, Finset.sum_mul]
  apply Nat.add_le_add (by split <;> simp)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : R i
  · simpa only [hi, ite_true, one_mul, ← eq] using hb i
  · simp [hi, fun k => mt (h i k) hi]

def hits (i : Fin t) (x : C t) := ∃ v, loc i v = x

lemma hit_mem {i : Fin t} {k : Fin 9} {x : C t} (h : x ∈ chain t (some (i,k))) : hits i x := by
  obtain ⟨v,_,hv⟩ := mem_map.mp h
  exact ⟨v,hv⟩

lemma hit_cases {i : Fin t} {x : C t} (h : hits i x) :
    x = .inl i.castSucc ∨ x = .inl i.succ ∨ ∃ k, x = .inr (i,k) := by
  obtain ⟨(_|_)|k,rfl⟩ := h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨k,rfl⟩)

lemma hit_one (x : C t) : countP (fun i => hits i x) ≤ 2 := by
  classical
  by_cases ht : t = 0
  · subst t; simp [countP]
  let j := Sum.elim Fin.val (fun p : Fin t × Fin 3 => p.1.val) x
  let f (r : Bool) : Fin t := ⟨(if r then j else j-1) % t,Nat.mod_lt _ (by omega)⟩
  refine (count_image _ f ?_).trans (by simp)
  intro i hi
  rcases hit_cases hi with rfl|rfl|⟨k,rfl⟩
  · exact ⟨true, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  · exact ⟨false, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  · exact ⟨true, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

lemma count_one [Fintype E] (P : E → Prop) (h : ∀ i j, P i → P j → i = j) : countP P ≤ 1 := by
  classical
  exact Finset.card_le_one.mpr fun i hi j hj => h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

lemma hit_two (x y : C t) (hne : x ≠ y) : countP (fun i => hits i x ∧ hits i y) ≤ 1 := by
  classical
  apply count_one
  rintro i j ⟨ix,iy⟩ ⟨jx,jy⟩
  rcases hit_cases ix with rfl|rfl|⟨k,rfl⟩ <;>
    rcases hit_cases iy with rfl|rfl|⟨l,rfl⟩ <;>
    have hx := hit_cases jx <;> have hy := hit_cases jy <;>
    simp [Fin.ext_iff] at hx hy hne ⊢ <;> omega



lemma chain_deg (x : C t) : deg (chain t) x ≤ 13 := by
  refine (chain_count _ (fun i => hits i x) 6 (fun _ _ => hit_mem) ?_).trans
    (by have := hit_one x; omega)
  intro i
  by_cases h : hits i x
  · obtain ⟨v,rfl⟩ := h
    simpa [countP,chain] using tileFacts.2.2.1 v
  · simp [countP, fun k => mt (@hit_mem t i k x) h]

lemma chain_codeg (x y : C t) (hne : x ≠ y) : codeg (chain t) x y ≤ 4 := by
  refine (chain_count _ (fun i => hits i x ∧ hits i y) 3
    (fun _ _ h => ⟨hit_mem h.1,hit_mem h.2⟩) ?_).trans (by have := hit_two x y hne; omega)
  intro i
  by_cases h : hits i x ∧ hits i y
  · obtain ⟨⟨v,rfl⟩,⟨r,rfl⟩⟩ := h
    simpa [countP,chain] using tileFacts.2.2.2 v r (fun he => hne (congrArg _ he))
  · have hn (k : Fin 9) : ¬ (x ∈ chain t (some (i,k)) ∧ y ∈ chain t (some (i,k))) :=
      fun he => h ⟨hit_mem he.1,hit_mem he.2⟩
    simp [countP,hn]


abbrev A (t : ℕ) := Fin 3 × ZMod t
abbrev B (t : ℕ) := ZMod t × ZMod t

section
variable [NeZero t]

def latin (t : ℕ) [NeZero t] (e : B t) : Finset (A t) :=
  {(0,e.1), (1,e.2), (2,e.1+e.2)}

lemma latin_uniform (e : B t) : (latin t e).card = 3 := by
  norm_num [latin]

lemma latin_good (e : B t) : Good (latin t e) (fun x => decide (x.1 = 0)) :=
  ⟨(0,e.1),by simp [latin],(1,e.2),by simp [latin],by simp⟩

lemma latin_unique (x y : A t) (hne : x ≠ y) (e f : B t)
    (h : x ∈ latin t e ∧ y ∈ latin t e) (g : x ∈ latin t f ∧ y ∈ latin t f) : e = f := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨k,l⟩
  simp [latin] at h g
  have h₁ : i = k → i+j = k+l → j = l := by rintro rfl; simp
  have h₂ : j = l → i+j = k+l → i = k := by rintro rfl; simp
  grind

lemma latin_simple : Function.Injective (latin t) := by
  intro e f h
  apply latin_unique (0,e.1) (1,e.2) (by simp)
  · simp [latin]
  · rw [← h]; simp [latin]

lemma latin_deg (x : A t) : deg (latin t) x = t := by
  classical
  rcases x with ⟨r,v⟩
  let f : ZMod t → B t := fun i => if r = 0 then (v,i) else if r = 1 then (i,v) else (i,v-i)
  have inj : Function.Injective f := by
    intro i j
    unfold f
    by_cases hr : r = 0 <;> by_cases hs : r = 1 <;> simp [hr,hs]
  have eq : (univ.filter fun e => (r,v) ∈ latin t e) = univ.image f := by
    ext ⟨i,j⟩
    fin_cases r <;> norm_num [latin,f,sub_eq_iff_eq_add',eq_sub_iff_add_eq',eq_comm]
  have hc : countP (fun e => (r,v) ∈ latin t e) = (univ.filter fun e => (r,v) ∈ latin t e).card := by
    unfold countP; congr 2
  unfold deg
  rw [hc,eq,card_image_of_injective _ inj,card_univ,ZMod.card]

abbrev D (t : ℕ) := C t ⊕ A t
abbrev F (t : ℕ) := J t ⊕ B t

def block (t : ℕ) [NeZero t] : F t → Finset (D t)
  | .inl e => (chain t e).map Function.Embedding.inl
  | .inr e => (latin t e).map Function.Embedding.inr

lemma block_uniform (ht : 2 ≤ t) (e : F t) : (block t e).card = 3 := by
  cases e <;> simp [block,chain_uniform ht,latin_uniform]

lemma block_simple : Function.Injective (block t) := by
  have dis (e : J t) (f : B t) : block t (.inl e) ≠ block t (.inr f) := by
    intro h
    have hm : Sum.inr (0,f.1) ∈ block t (.inl e) := by rw [h]; simp [block,latin]
    simp [block] at hm
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl (chain_simple t (map_injective Function.Embedding.inl h))
  · exact (dis e f h).elim
  · exact (dis f e h.symm).elim
  · exact congrArg Sum.inr (latin_simple (map_injective Function.Embedding.inr h))

lemma count_lift {U : Type} [Fintype E] [Fintype U] (P : E → Prop) (Q : U → Prop)
    (f : U → E) (h : ∀ e, P e → ∃ i, Q i ∧ f i = e) : countP P ≤ countP Q := by
  classical
  refine le_trans (card_le_card (t := (univ.filter Q).image f) ?_) card_image_le
  intro e he
  obtain ⟨i,hi,heq⟩ := h e (mem_filter.mp he).2
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,heq⟩

lemma block_deg (x : D t) : deg (block t) x ≤ max t 13 := by
  cases x with
  | inl v =>
    refine le_trans ?_ ((chain_deg v).trans (le_max_right _ _))
    apply count_lift _ _ Sum.inl
    rintro (e|e) h <;> simp [block] at h ⊢
    exact h
  | inr v =>
    refine le_trans ?_ ((latin_deg v).le.trans (le_max_left _ _))
    apply count_lift _ _ Sum.inr
    rintro (e|e) h <;> simp [block] at h ⊢
    exact h

lemma block_codeg (x y : D t) (hne : x ≠ y) : codeg (block t) x y ≤ 4 := by
  rcases x with v|v <;> rcases y with w'|w'
  · refine le_trans ?_ (chain_codeg v w' (fun e => hne (congrArg _ e)))
    apply count_lift _ _ Sum.inl
    rintro (e|e) h <;> simp [block] at h ⊢
    exact h
  · apply le_trans (count_one _ ?_) (by decide)
    rintro (e|e) f h <;> simp [block] at h
  · apply le_trans (count_one _ ?_) (by decide)
    rintro (e|e) f h <;> simp [block] at h
  · apply le_trans (count_one _ ?_) (by decide)
    rintro (e|e) (f|f) h g <;> simp [block] at h g ⊢
    exact latin_unique v w' (fun e => hne (congrArg _ e)) e f h g


def copies (t : ℕ) := t^(4*t+1)
abbrev I (t : ℕ) := Fin (copies t)
abbrev Vert (t : ℕ) := I t × D t
abbrev Edge (t : ℕ) := I t × F t

def tag (i : I t) : D t ↪ Vert t := ⟨Prod.mk i, fun _ _ h => (Prod.mk.inj h).2⟩
def H (t : ℕ) [NeZero t] (e : Edge t) := (block t e.2).map (tag e.1)

lemma hmem (i j : I t) (v : D t) (e : F t) :
    (i,v) ∈ H t (j,e) ↔ j = i ∧ v ∈ block t e := by
  change (i,v) ∈ (block t e).map (tag j) ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,hx⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,rfl⟩

lemma uniform (ht : 2 ≤ t) (e : Edge t) : (H t e).card = 3 := by
  rw [H,card_map,block_uniform ht]

lemma simple (ht : 2 ≤ t) : Function.Injective (H t) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (block t e).card by rw [block_uniform ht]; decide)
  have hh := (hmem i i v e).mpr ⟨rfl,hv⟩
  rw [h,hmem] at hh
  obtain rfl := hh.1
  exact congrArg (Prod.mk j) (block_simple (map_injective (tag j) h))

lemma degree (x : Vert t) : deg (H t) x ≤ max t 13 := by
  obtain ⟨i,v⟩ := x
  refine le_trans ?_ (block_deg v)
  apply count_lift _ _ (Prod.mk i)
  rintro ⟨j,e⟩ h
  rw [hmem] at h
  exact ⟨e,h.2,by rw [h.1]⟩

lemma pair_degree (x y : Vert t) (hne : x ≠ y) : codeg (H t) x y ≤ 4 := by
  obtain ⟨i,v⟩ := x
  obtain ⟨j,r⟩ := y
  by_cases he : i = j
  · subst j
    refine le_trans ?_ (block_codeg v r (fun h => hne (by rw [h])))
    apply count_lift _ _ (Prod.mk i)
    rintro ⟨l,e⟩ h
    simp only [hmem] at h
    exact ⟨e,⟨h.1.2,h.2.2⟩,by rw [h.1.1]⟩
  · apply le_trans (count_one _ ?_) (by decide)
    rintro ⟨l,e⟩ f h
    simp only [hmem] at h
    exact (he (h.1.1.symm.trans h.2.1)).elim

lemma ccard (t : ℕ) : Fintype.card (C t) = 4*t+1 := by
  simp [C]; omega

lemma vertices : Fintype.card (Vert t) = copies t * (7*t+1) := by
  simp only [Vert,D,A,I,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,ZMod.card]
  ring

lemma edges : Fintype.card (Edge t) = copies t * (t^2+9*t+1) := by
  simp only [Edge,I,F,J,B,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_option,ZMod.card]
  ring

lemma colour_iff (ht : 2 ≤ t) (W : Vert t → Prop) :
    Colourable (H t) W ↔ ∀ i : I t, ¬ ∀ v : C t, W (i,.inl v) := by
  constructor
  · rintro ⟨c,h⟩ i hi
    apply chain_bad ht
    refine ⟨fun v => c (i,.inl v), fun e _ => ?_⟩
    have hh := h (i,.inl e) (by
      rintro ⟨j,x⟩ hm
      rw [hmem] at hm
      obtain ⟨rfl,hx⟩ := hm
      obtain ⟨v,_,rfl⟩ := mem_map.mp hx
      exact hi v)
    simp only [H,block,good_map] at hh
    exact hh
  · intro h
    have ex (i : I t) : ∃ c : C t → Bool, Proper (chain t) (fun v => W (i,.inl v)) c := by
      obtain ⟨d,hd⟩ := not_forall.mp (h i)
      obtain ⟨c,hc⟩ := chain_delete ht d
      exact ⟨c,fun e he => hc e (fun v hv eq => hd (eq ▸ he v hv))⟩
    choose c hc using ex
    refine ⟨fun x => Sum.elim (c x.1) (fun r => decide (r.1 = 0)) x.2, ?_⟩
    rintro ⟨i,e|e⟩ he <;> simp only [H,block,good_map]
    · apply hc i e
      intro v hv
      exact he (i,.inl v) ((hmem _ _ _ _).mpr ⟨rfl,mem_map.mpr ⟨v,hv,rfl⟩⟩)
    · exact latin_good e


lemma small (ht : 2 ≤ t) (S : Finset (Vert t)) (hs : S.card < 4*t+1) :
    Choosable (H t) (· ∈ S) := by
  have h : Colourable (H t) (· ∈ S) := by
    rw [colour_iff ht]
    intro i hi
    let f : C t ↪ Vert t := Function.Embedding.inl.trans (tag i)
    have sub : univ.map f ⊆ S := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_map.mp hv
      exact hi x
    have := card_le_card sub
    rw [card_map,card_univ,ccard] at this
    omega
  obtain ⟨c,hc⟩ := h
  intro lists hl
  refine ⟨c,hc,fun x => ?_⟩
  rw [eq_univ_of_card _ (show (lists x).card = Fintype.card Bool by simp [hl])]
  simp
end


/-! Finite Bernoulli product measure, written as a sum over all retention masks. -/
open Classical
lemma prob_neg [Fintype V] (p : ℝ) (P : (V → Bool) → Prop) :
    prob p (fun m => ¬ P m) = 1 - prob p P := by
  rw [eq_sub_iff_add_eq, prob,prob,← Finset.sum_add_distrib]
  calc
    _ = ∑ m : V → Bool, ∏ v, coin p (m v) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : P m <;> simp [h]
    _ = 1 := by
      rw [← Fintype.prod_sum (fun (_ : V) (r : Bool) => coin p r)]
      simp [coin]

lemma prob_all [Fintype V] (p : ℝ) (P : V → Bool → Prop) :
    prob p (fun m => ∀ v, P v (m v)) =
    ∏ v, ∑ r : Bool, if P v r then coin p r else 0 := by
  rw [prob,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.prod_ite_zero]
  congr 1

lemma prob_rows {U : Type} [Fintype U] [Fintype V] (p : ℝ) (P : (V → Bool) → Prop) :
    prob p (fun m : U × V → Bool => ∀ i, P (fun v => m (i,v))) =
    (prob p P) ^ Fintype.card U := by
  have h : (prob p P) ^ Fintype.card U = ∏ _ : U, prob p P := by simp
  rw [h,prob]
  simp only [prob]
  rw [Fintype.prod_sum]
  let : DecidableEq (U × V) := fun x y => Classical.propDecidable (x = y)
  apply Fintype.sum_equiv (Equiv.curry U V Bool)
  intro m
  rw [Fintype.prod_ite_zero,Fintype.prod_prod_type]
  apply ite_congr rfl <;> intros <;> rfl

section
variable [NeZero t]
lemma no_small (ht : 2 ≤ t) (k : ℕ) (hk : k < 4*t+1) (p : ℝ) :
    badSmall (H t) k p = 0 := by
  unfold badSmall prob
  apply Finset.sum_eq_zero
  intro m _
  rw [ite_eq_right]
  rintro ⟨S,h,_,hb⟩
  exact hb (small ht S (lt_of_le_of_lt h hk))

def full (m : D t → Bool) := ∀ v : C t, m (.inl v) = true

lemma full_prob (p : ℝ) : prob p (@full t) = p^(4*t+1) := by
  let P : D t → Bool → Prop := Sum.elim (fun _ r => r = true) (fun _ _ => True)
  have h : @full t = fun m => ∀ v, P v (m v) := by
    funext m
    apply propext
    constructor
    · rintro hm (v|v)
      · exact hm v
      · trivial
    · exact fun hm v => hm (.inl v)
  rw [h,prob_all,Fintype.prod_sum_type]
  simp [P,coin]
  congr 1; omega

lemma exact_failure (ht : 2 ≤ t) (p : ℝ) :
    failure (H t) p = 1 - (1 - p^(4*t+1)) ^ copies t := by
  unfold failure
  rw [prob_neg]
  simp_rw [colour_iff ht]
  have h := prob_rows (U := I t) p (fun m => ¬ @full t m)
  rw [prob_neg,full_prob,Fintype.card_fin] at h
  exact congrArg (fun r => 1-r) h

lemma miss_bound (ht : 2 ≤ t) :
    1 - failure (H t) (2 / t) ≤ Real.exp (-(2:ℝ)^(4*t+1)) := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hpos : (0:ℝ) < t := by linarith
  have hl : (2:ℝ)/t ≤ 1 := (div_le_one hpos).mpr ht'
  let q := ((2:ℝ)/t)^(4*t+1)
  have hq : 0 ≤ 1-q := sub_nonneg.mpr (pow_le_one₀ (by positivity) hl)
  rw [exact_failure ht,sub_sub_cancel]
  calc
    _ ≤ (Real.exp (-q)) ^ copies t :=
      pow_le_pow_left₀ hq (by linarith [Real.add_one_le_exp (-q)]) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [copies,Nat.cast_pow,q,div_pow,mul_neg]
      field_simp

lemma miss_nonneg (ht : 2 ≤ t) :
    0 ≤ 1 - failure (H t) (2 / t) := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  rw [exact_failure ht,sub_sub_cancel]
  exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity)
    ((div_le_one (by linarith : (0:ℝ) < t)).mpr ht'))) _
end


/-! Problem 2.12 uses s=3, r=2. The index n below corresponds to t=n+2. -/
namespace TripleSystem
lemma pH_eq (G : TripleSystem) : G.pH = (Real.sqrt G.density)⁻¹ := by
  rw [pH,density,← Real.sqrt_inv,inv_div]
end TripleSystem
open TripleSystem


def family (n : ℕ) : TripleSystem where
  V := Vert (n+2)
  E := Edge (n+2)
  edge := H (n+2)
  simple := simple (by omega)
  uniform := uniform (by omega)
  nonempty := by rw [edges]; unfold copies; positivity

def q (n : ℕ) : ℝ := 2 / (↑(n+2 : ℕ) : ℝ)
lemma valid : ProbSeq q := by
  intro n
  unfold q
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    push_cast; linarith

lemma growth : Tendsto (fun n => Fintype.card (family n).V) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  change n ≤ Fintype.card (Vert (n+2))
  rw [vertices]
  exact le_trans (show n ≤ 7*(n+2)+1 by omega)
    (Nat.le_mul_of_pos_left _ (by unfold copies; positivity))

lemma A4_family : A4 family := by
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (no_small (t := n+2) (by omega) k (by omega) _).symm

lemma whp : FailsWhp family q := by
  have ha : Tendsto (fun n : ℕ => 4*(n+2)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 4*(n+2)+1 by omega) tendsto_id
  have hb := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp ha))
  have hc : Tendsto (fun n => 1 - failure (family n).edge (q n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun n => miss_nonneg (t := n+2) (by omega))
      (Eventually.of_forall fun n => miss_bound (t := n+2) (by omega))
  unfold FailsWhp
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hc

lemma density_formula (n : ℕ) :
    (family n).density =
      ((↑(n+2 : ℕ) : ℝ)^2 + 9*↑(n+2 : ℕ) + 1) / (7*↑(n+2 : ℕ) + 1) := by
  change (Fintype.card (Edge (n+2)) : ℝ) / Fintype.card (Vert (n+2)) = _
  rw [vertices,edges]
  have h : (copies (n+2) : ℝ) ≠ 0 := by unfold copies; positivity
  push_cast
  rw [mul_div_mul_left _ _ h]

lemma density_bounds (n : ℕ) :
    (↑(n+2 : ℕ) : ℝ) / 8 ≤ (family n).density ∧
    (family n).density ≤ 2 * ↑(n+2 : ℕ) := by
  rw [density_formula]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    push_cast; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast; nlinarith

lemma density_pos (n : ℕ) : 0 < (family n).density :=
  lt_of_lt_of_le (by positivity) (density_bounds n).1

lemma sqrt_grows : Tendsto (fun n => Real.sqrt (family n).density) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop_mono (fun n => (density_bounds n).1)
  have h : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ n+2 by omega) tendsto_id
  exact (tendsto_natCast_atTop_atTop.comp h).atTop_div_const (by norm_num)


lemma scale (n : ℕ) :
    (family n).pH * (family n).density = Real.sqrt (family n).density := by
  have hp := density_pos n
  have hs := Real.sqrt_pos.mpr hp
  rw [pH_eq,inv_mul_eq_div,div_eq_iff hs.ne',← pow_two,Real.sq_sqrt hp.le]

lemma nonclustered_family : Nonclustered family := by
  constructor
  · rw [isBigO_iff]
    refine ⟨8,?_⟩
    filter_upwards [eventually_ge_atTop 13] with n hn
    have hd : (family n).delta1 ≤ ↑(n+2 : ℕ) := by
      unfold delta1
      apply Nat.cast_le.mpr
      apply Finset.sup_le
      intro x _
      exact (degree (t := n+2) x).trans (max_le le_rfl (by omega))
    rw [Real.norm_of_nonneg (show 0 ≤ (family n).delta1 by unfold delta1; positivity),
      Real.norm_of_nonneg (density_pos n).le]
    linarith [(density_bounds n).1]
  · rw [isLittleO_iff]
    intro c hc
    filter_upwards [sqrt_grows.eventually (eventually_ge_atTop (4/c))] with n hn
    have hd : (family n).delta2 ≤ 4 := by
      unfold delta2
      norm_cast
      apply Finset.sup_le
      intro xy hxy
      exact pair_degree (t := n+2) xy.1 xy.2 (mem_filter.mp hxy).2
    rw [scale,Real.norm_of_nonneg (show 0 ≤ (family n).delta2 by unfold delta2; positivity),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hd.trans ((div_le_iff₀ hc).mp hn |>.trans_eq (mul_comm _ _))

lemma below : q =o[atTop] (fun n => (family n).pH) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [sqrt_grows.eventually (eventually_ge_atTop (4/c))] with n hn
  have hp := density_pos n
  have hs := Real.sqrt_pos.mpr hp
  have hq := (valid n).1
  rw [pH_eq,Real.norm_of_nonneg hq,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ← div_eq_mul_inv,le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,← pow_two,Real.sq_sqrt hp.le]
  have h4 : 4 ≤ c * Real.sqrt (family n).density := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hn
  apply le_trans _ h4
  unfold q
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [(density_bounds n).2]

/-- The witness: probabilities `q n = 2/(n+2) = o(p_H)` at which `H_p` is whp not 2-colourable. -/
theorem counterexample_proof :
    ∃ G : ℕ → TripleSystem,
      Tendsto (fun n => Fintype.card (G n).V) atTop atTop ∧
      Nonclustered G ∧ A4 G ∧
      ∃ p : ℕ → ℝ, ProbSeq p ∧ p =o[atTop] (fun n => (G n).pH) ∧ FailsWhp G p :=
  ⟨family,growth,nonclustered_family,A4_family,q,valid,below,whp⟩

end
end Friedgut212
