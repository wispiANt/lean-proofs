module

public import KSReduction

@[expose] public section

/-! Clean bounded-depth exploration after forgetting the two bipartition tags.
Deleting a label removes its row and its column. Only local cleanliness
needs the stronger undirected separation, while messages still follow the
original alternating orientations. -/

namespace KSLocal
open KS KSWarning KSExposure Finset
noncomputable section
variable {V : Type}

def adj (E : V → V → Prop) (i j : V) := E i j ∨ E j i
def drop (E : V → V → Prop) (i j k : V) := E j k ∧ j ≠ i ∧ k ≠ i

def near (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, i, j => i = j
  | d+1, i, j => ∃ k, (i = k ∨ adj E i k) ∧ near E d k j

variable {E F : V → V → Prop} {i j k : V} {d : ℕ}

theorem near_refl (E : V → V → Prop) (d : ℕ) (i : V) : near E d i i := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨i, Or.inl rfl, ih⟩

theorem near_more (h : near E d i j) : near E (d+1) i j :=
  ⟨i, Or.inl rfl, h⟩

theorem near_append (h : near E d i j) (hjk : j = k ∨ adj E j k) :
    near E (d+1) i k := by
  induction d generalizing i with
  | zero =>
    change i = j at h
    subst i
    exact ⟨k,hjk,rfl⟩
  | succ d ih =>
    obtain ⟨u,hu,h⟩ := h
    exact ⟨u,hu,ih h⟩

theorem near_symm (h : near E d i j) : near E d j i := by
  induction d generalizing i with
  | zero => exact Eq.symm h
  | succ d ih =>
    obtain ⟨k,hk,h⟩ := h
    exact near_append (ih h) (hk.imp Eq.symm Or.symm)

theorem near_mono (sub : ∀ u v, E u v → F u v) (h : near E d i j) :
    near F d i j := by
  induction d generalizing i with
  | zero => exact h
  | succ d ih =>
    obtain ⟨k,hk,h⟩ := h
    exact ⟨k,hk.imp_right (Or.imp (sub _ _) (sub _ _)),ih h⟩

theorem near_adj (sub : ∀ u v, adj E u v → adj F u v) (h : near E d i j) :
    near F d i j := by
  induction d generalizing i with
  | zero => exact h
  | succ d ih =>
    obtain ⟨k,hk,h⟩ := h
    exact ⟨k,hk.imp_right (sub _ _),ih h⟩

variable [Fintype V]
open scoped Classical in
def neigh (E : V → V → Prop) (i : V) := univ.filter (adj E i)

@[simp] theorem mem_neigh : j ∈ neigh E i ↔ adj E i j := by
  classical simp [neigh]

def bounded (E : V → V → Prop) (K t : ℕ) (i : V) :=
  ∀ j, near E t i j → (neigh E j).card ≤ K

def cap (E : V → V → Prop) (K : ℕ) (i j : V) :=
  E i j ∧ (neigh E i).card ≤ K ∧ (neigh E j).card ≤ K

open scoped Classical in
def ball (E : V → V → Prop) (d : ℕ) (i : V) := univ.filter (near E d i)
@[simp] theorem mem_ball : j ∈ ball E d i ↔ near E d i j := by
  classical simp [ball]

variable {K : ℕ}

theorem near_cap (hb : bounded E K d i) (h : near E d i j) :
    near (cap E K) d i j := by
  induction d generalizing i with
  | zero => exact h
  | succ d ih =>
    obtain ⟨k,hk,h⟩ := h
    have a := hb i (near_refl _ _ _)
    have b := hb k ⟨k,hk,near_refl _ _ _⟩
    exact ⟨k,hk.imp_right (Or.imp (fun t => ⟨t,a,b⟩) (fun t => ⟨t,b,a⟩)),
      ih (fun m hm => hb m ⟨k,hk,hm⟩) h⟩

theorem cap_neigh (E : V → V → Prop) (K : ℕ) (i : V) :
    (neigh (cap E K) i).card ≤ K := by
  by_cases h : (neigh E i).card ≤ K
  · refine le_trans (card_le_card ?_) h
    intro j hj
    exact mem_neigh.mpr ((mem_neigh.mp hj).imp And.left And.left)
  · have e : neigh (cap E K) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact h ((mem_neigh.mp hj).elim (fun a => a.2.1) (fun a => a.2.2))
    simp [e]

theorem cap_card (E : V → V → Prop) (K d : ℕ) (i : V) :
    (ball (cap E K) d i).card ≤ (K+1)^d := by
  classical
  induction d generalizing i with
  | zero =>
    have h : ball (cap E K) 0 i = {i} := by ext; simp [near,eq_comm]
    simp [h]
  | succ d ih =>
    let S := insert i (neigh (cap E K) i)
    have a : S.card ≤ K+1 := (card_insert_le _ _).trans (Nat.succ_le_succ (cap_neigh _ _ _))
    have sub : ball (cap E K) (d+1) i ⊆ S.biUnion (ball (cap E K) d) := by
      intro j hj
      obtain ⟨k,hk,h⟩ := mem_ball.mp hj
      exact mem_biUnion.mpr ⟨k,mem_insert.mpr (hk.imp Eq.symm mem_neigh.mpr),mem_ball.mpr h⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun j _ => ih j)).trans ?_
    rw [sum_const,smul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ a

def clean (K : ℕ) : ℕ → (V → V → Prop) → V → Prop
  | 0, E, i => (neigh E i).card ≤ K
  | t+1, E, i => (neigh E i).card ≤ K ∧ ¬ E i i ∧
      (∀ j, adj E i j → clean K t (drop E i) j) ∧
      ∀ j, adj E i j → ∀ k, adj E i k → near (drop E i) t j k → j = k

theorem clean_mono (sub : ∀ u v, E u v → F u v) (h : clean K d F i) :
    clean K d E i := by
  induction d generalizing E F i with
  | zero =>
    exact le_trans (card_le_card (fun a ha =>
      mem_neigh.mpr ((mem_neigh.mp ha).imp (sub _ _) (sub _ _)))) h
  | succ d ih =>
    have s : ∀ a b, adj E a b → adj F a b :=
      fun a b e => e.imp (sub _ _) (sub _ _)
    have ds : ∀ a b, drop E i a b → drop F i a b :=
      fun a b e => ⟨sub _ _ e.1,e.2⟩
    exact ⟨le_trans (card_le_card (fun a ha => mem_neigh.mpr (s _ _ (mem_neigh.mp ha)))) h.1,
      fun e => h.2.1 (sub _ _ e),fun a ha => ih ds (h.2.2.1 a (s _ _ ha)),
      fun a ha b hb n => h.2.2.2 a (s _ _ ha) b (s _ _ hb) (near_mono ds n)⟩

omit [Fintype V] in
theorem near_drop (h : near E (d+1) i j) (ne : j ≠ i) :
    ∃ k, adj E i k ∧ near (drop E i) d k j := by
  induction d generalizing j with
  | zero =>
    obtain ⟨k,e,w⟩ := h
    change k = j at w
    subst k
    exact ⟨j, e.resolve_left ne.symm, rfl⟩
  | succ d ih =>
    obtain ⟨u,e,w⟩ := near_symm h
    by_cases hu : u = i
    · subst u
      exact ⟨j,(e.resolve_left ne).symm, near_refl _ _ _⟩
    obtain ⟨k,hk,nk⟩ := ih (near_symm w) hu
    exact ⟨k,hk,near_append nk (e.imp Eq.symm
      (fun a => a.symm.imp (fun b => ⟨b,hu,ne⟩) (fun b => ⟨b,ne,hu⟩)))⟩

theorem clean_bounded (h : clean K d E i) : bounded E (K+d) d i := by
  classical
  induction d generalizing E i with
  | zero =>
    intro j n
    change i = j at n
    subst j
    exact h
  | succ d ih =>
    intro j n
    by_cases ne : j = i
    · subst j
      exact h.1.trans (Nat.le_add_right _ _)
    obtain ⟨k,hk,nk⟩ := near_drop n ne
    have b := ih (h.2.2.1 k hk) j nk
    have sub : neigh E j ⊆ insert i (neigh (drop E i) j) := by
      intro z hz
      by_cases eq : z = i
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_neigh.mpr ((mem_neigh.mp hz).imp
        (fun e => ⟨e,ne,eq⟩) (fun e => ⟨e,eq,ne⟩))))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ b))

/-- All proper descendants of a nonbacktracking walk satisfy the predicate. -/
def below (E : V → V → Prop) (P : V → Prop) : ℕ → V → V → Prop
  | 0, _, _ => True
  | d+1, i, parent => ∀ j, j ≠ parent → adj E i j → P j ∧ below E P d j i

def safe (E : V → V → Prop) (d : ℕ) (i : V) : Prop :=
  ∀ j, adj E i j → j ≠ i ∧ below E (· ≠ i) d j i

omit [Fintype V] in
theorem below_avoid {P : V → Prop} {parent : V}
    (inside : below (drop E i) P d k parent)
    (isolated : k ≠ i ∧ ¬ adj E i k)
    (sep : ∀ z, near (drop E i) d k z → P z → z ≠ i ∧ ¬ adj E i z) :
    below E (· ≠ i) d k parent := by
  induction d generalizing k parent with
  | zero => trivial
  | succ d ih =>
    intro v vp e
    have ne : v ≠ i := by rintro rfl; exact isolated.2 e.symm
    have ev : adj (drop E i) k v :=
      e.imp (fun b => ⟨b,isolated.1,ne⟩) (fun b => ⟨b,ne,isolated.1⟩)
    obtain ⟨pv,hv⟩ := inside v vp ev
    exact ⟨ne, ih hv (sep v ⟨v,.inr ev,near_refl _ _ _⟩ pv)
      (fun z nz => sep z ⟨v,.inr ev,nz⟩)⟩

omit [Fintype V] in
theorem drop_ne (n : near (drop E i) d j k) (ne : j ≠ i) : k ≠ i := by
  induction d generalizing j with
  | zero => exact Eq.mp (congrArg (· ≠ i) n) ne
  | succ d ih =>
    obtain ⟨u,e,h⟩ := n
    apply ih h
    rcases e with rfl|e|e
    · exact ne
    · exact e.2.2
    · exact e.2.1

theorem clean_safe (h : clean K (d+1) E i) : safe E d i := by
  induction d generalizing E i with
  | zero =>
    intro j e
    exact ⟨by rintro rfl; exact h.2.1 (e.elim id id), trivial⟩
  | succ d ih =>
    intro j e
    have ne : j ≠ i := by rintro rfl; exact h.2.1 (e.elim id id)
    refine ⟨ne, ?_⟩
    intro v vi ev
    have ev' : adj (drop E i) j v :=
      ev.imp (fun b => ⟨b,ne,vi⟩) (fun b => ⟨b,vi,ne⟩)
    obtain ⟨vj,b⟩ := ih (h.2.2.1 j e) v ev'
    have sep : ∀ z, near (drop E i) d v z → z ≠ j → z ≠ i ∧ ¬ adj E i z :=
      fun z nz zj => ⟨drop_ne nz vi, fun ez =>
        zj (h.2.2.2 j e z ez ⟨v,.inr ev',nz⟩).symm⟩
    exact ⟨vi, below_avoid b (sep v (near_refl _ _ _) vj) sep⟩

section Messages
omit [Fintype V]
/-- Unified alternation. At odd depths this is a left-to-right X message,
at even depths with reversed orientation a Y message. -/
def signal : ℕ → (V → V → Prop) → V → V → Prop
  | 0, _, _, _ => True
  | t+1, E, i, j => ∀ k, k ≠ j → E i k → ¬ signal t (rev E) k i

def root : ℕ → (V → V → Prop) → V → Prop
  | 0, _, _ => True
  | t+1, E, i => ∀ k, E i k → ¬ signal t (rev E) k i

theorem below_rev {P : V → Prop} (h : below E P d j k) :
    below (rev E) P d j k := by
  induction d generalizing j k with
  | zero => trivial
  | succ d ih =>
    intro v ne e
    obtain ⟨a,b⟩ := h v ne e.symm
    exact ⟨a, ih b⟩

theorem drop_rev (E : V → V → Prop) (i : V) :
    rev (drop E i) = drop (rev E) i := by
  funext j k
  simp only [drop,rev,and_comm (a := k ≠ i) (b := j ≠ i)]

theorem signal_drop (ne : j ≠ i) (b : below E (· ≠ i) d j k) :
    signal d E j k ↔ signal d (drop E i) j k := by
  induction d generalizing E j k with
  | zero => rfl
  | succ d ih =>
    rw [signal,signal,drop_rev]
    constructor
    · rintro h z nz ⟨ez,_,_⟩
      obtain ⟨a,t⟩ := b z nz (.inl ez)
      exact fun e => h z nz ez ((ih a (below_rev t)).mpr e)
    · intro h z nz ez
      obtain ⟨a,t⟩ := b z nz (.inl ez)
      exact fun e => h z nz ⟨ez,ne,a⟩ ((ih a (below_rev t)).mp e)

theorem signal_cavity (h : safe E d i) (e : E i j) :
    signal d (rev E) j i ↔ root d (rev (drop E i)) j := by
  obtain ⟨ne,b⟩ := h j (.inl e)
  rw [signal_drop ne (below_rev b),← drop_rev]
  cases d with
  | zero => rfl
  | succ d =>
    rw [signal,root]
    exact ⟨fun a u eu => a u eu.2.1 eu,fun a u _ => a u⟩

theorem root_cavity (h : safe E d i) :
    root (d+1) E i ↔ ∀ j, E i j → ¬ root d (rev (drop E i)) j := by
  rw [root]
  exact ⟨fun a j e t => a j e ((signal_cavity h e).mpr t),
    fun a j e t => a j e ((signal_cavity h e).mp t)⟩

theorem msg_signal (E : V → V → Prop) (t : ℕ) (i j : V) :
    msg E (t+1) i j ↔ signal (2*t+1) E i j := by
  induction t generalizing i j with
  | zero =>
    simp [msg,signal]
  | succ t ih =>
    rw [Nat.mul_succ]
    rw [msg]
    simp only [ih,signal]
    push Not
    rfl

theorem full_root (E : V → V → Prop) (t : ℕ) (i : V) :
    full E t i ↔ root (2*t+1) E i := by
  cases t with
  | zero => simp [full,msg,root,signal]
  | succ t =>
    rw [Nat.mul_succ]
    simp only [full,msg_signal,root,signal]
    push Not
    rfl

end Messages
end
end KSLocal
