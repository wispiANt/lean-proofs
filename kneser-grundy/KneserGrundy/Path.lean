module

public import KneserGrundy.Balance
public import KneserGrundy.Finite

@[expose] public section
namespace KneserGrundy.Pairs
open Finset
variable {n r m : ℕ} (P : Pairs n r m) (x : Fin n)

def pre (m t : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < t
def post (m t : ℕ) : Finset (Fin m) := univ.filter fun i => t ≤ i.val
def a (t : ℕ) := #(outIx x P.A (pre m t))
def b (t : ℕ) := #(outIx x P.B (post m t))

@[simp] theorem pre_mem {t : ℕ} {i : Fin m} : i ∈ pre m t ↔ i.val < t := by simp [pre]
@[simp] theorem post_mem {t : ℕ} {i : Fin m} : i ∈ post m t ↔ t ≤ i.val := by simp [post]
@[simp] theorem start : P.a x 0 = 0 := by simp [a,outIx,pre]
@[simp] theorem finish : P.b x m = 0 := by
  have he : post m m = ∅ := by ext; simp
  simp [b,outIx,he]

theorem ordinary (t : ℕ) : P.Split x (pre m t) (post m t) where
  cover := by ext; simp; omega
  order := by simp only [pre_mem,post_mem]; intros; omega
  shared := by simp only [pre_mem,post_mem]; intros; omega

@[simp] theorem ordinary_inter (m t : ℕ) : pre m t ∩ post m t = ∅ := by
  ext; simp

theorem delta (t : ℕ) (ht : t < m) :
    P.a x (t+1) = P.a x t + (if x ∈ P.A ⟨t,ht⟩ then 0 else 1) ∧
    P.b x t = P.b x (t+1) + (if x ∈ P.B ⟨t,ht⟩ then 0 else 1) := by
  let i : Fin m := ⟨t,ht⟩
  have h1 : pre m (t+1) = insert i (pre m t) := by ext; simp [i,Fin.ext_iff]; omega
  have h2 : post m t = insert i (post m (t+1)) := by ext; simp [i,Fin.ext_iff]; omega
  have ha : i ∉ outIx x P.A (pre m t) := by simp [outIx,i]
  have hb : i ∉ outIx x P.B (post m (t+1)) := by simp [outIx,i]
  unfold outIx at ha hb
  constructor
  · unfold a outIx
    rw [h1,filter_insert]
    by_cases h : x ∈ P.A i
    · simp [h,show (⟨t,ht⟩ : Fin m) = i from rfl]
    · rw [ite_eq_left h,card_insert_of_notMem ha,ite_eq_right h]
  · unfold b outIx
    rw [h2,filter_insert]
    by_cases h : x ∈ P.B i
    · simp [h,show (⟨t,ht⟩ : Fin m) = i from rfl]
    · rw [ite_eq_left h,card_insert_of_notMem hb,ite_eq_right h]

theorem step {t : ℕ} (ht : t ≤ m) :
    ∀ i < t, P.a x i ≤ P.a x (i+1) ∧ P.a x (i+1) ≤ P.a x i + 1 ∧
      P.b x (i+1) ≤ P.b x i ∧ P.b x i ≤ P.b x (i+1) + 1 := by
  intro i hi
  obtain ⟨ha,hb⟩ := P.delta x i (by omega)
  split_ifs at ha hb <;> omega

theorem balance :
    ∃ t d : ℕ, t+d ≤ m ∧ d ≤ 1 ∧ P.a x t + d = P.b x t ∧
      P.a x (t+d) = P.b x t ∧ P.Split x (pre m (t+d)) (post m t) ∧
      #(pre m (t+d) ∩ post m t) = d := by
  have h : ∃ t, P.b x t ≤ P.a x t := ⟨m,by simp⟩
  let u := Nat.find h
  have hu : P.b x u ≤ P.a x u := Nat.find_spec h
  have hm : u ≤ m := Nat.find_min' h (by simp)
  by_cases he : P.a x u = P.b x u
  · exact ⟨u,0,hm,by decide,he,he,P.ordinary x u,by simp⟩
  have hp : 0 < u := by
    by_contra! hh
    have : u = 0 := by omega
    rw [this,P.start] at hu he
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [ht] at hu hm he
  simp only [Nat.succ_eq_add_one] at hu he
  have hlt : P.a x t < P.b x t := lt_of_not_ge (Nat.find_min h (show t < u by omega))
  obtain ⟨ha,hb⟩ := P.delta x t hm
  have hA : x ∉ P.A ⟨t,hm⟩ := by
    intro h'
    rw [ite_eq_left h'] at ha
    split at hb <;> omega
  have hB : x ∉ P.B ⟨t,hm⟩ := by
    intro h'
    rw [ite_eq_left h'] at hb
    split at ha <;> omega
  rw [ite_eq_right hA] at ha
  rw [ite_eq_right hB] at hb
  refine ⟨t,1,hm,le_rfl,by omega,by omega,⟨?_,?_,?_⟩,?_⟩
  · ext; simp; omega
  · simp only [pre_mem,post_mem]; intros; omega
  · intro i hi hj
    rw [pre_mem] at hi
    rw [post_mem] at hj
    have h' : i = ⟨t,hm⟩ := Fin.ext (by simp; omega)
    rw [h']
    exact ⟨hA,hB⟩
  · have h' : pre m (t+1) ∩ post m t = {⟨t,hm⟩} := by
      ext; simp [Fin.ext_iff]; omega
    rw [h',card_singleton]

variable {P x} {I J : Finset (Fin m)}

theorem Split.deficit (h : P.Split x I J) (hn : r ≤ n) (hk : (n-1).choose (r-1) < m) :
    #(common (n-r) (outside x P.A I) (outside x P.B J)) + #(I ∩ J) <
      #(outIx x P.A I) + #(outIx x P.B J) := by
  have he := h.exclusion hn
  have hc := h.kept_count
  omega

def LexBound (n r : ℕ) : Prop :=
  ∀ L R : Finset (Finset (Fin (n-1))), (∀ s ∈ L, #s = r) → (∀ s ∈ R, #s = r) →
    Finite.B n r #L #R ≤ #(common (n-r) L R)

theorem Split.lex_deficit (h : P.Split x I J) (hn : r ≤ n) (hk : (n-1).choose (r-1) < m)
    (hlex : LexBound n r) :
    Finite.B n r #(outIx x P.A I) #(outIx x P.B J) + #(I ∩ J) <
      #(outIx x P.A I) + #(outIx x P.B J) := by
  have he := hlex _ _ (outside_size (I := I) (x := x) P.sizeA)
    (outside_size (I := J) (x := x) P.sizeB)
  rw [outside_card _ P.injA,outside_card _ P.injB] at he
  exact lt_of_le_of_lt (Nat.add_le_add_right he _) (h.deficit hn hk)

theorem ordinary_deficit (P : Pairs n r m) (x : Fin n) (t : ℕ) (hn : r ≤ n)
    (hk : (n-1).choose (r-1) < m) (hlex : LexBound n r) :
    Finite.B n r (P.a x t) (P.b x t) < P.a x t + P.b x t := by
  simpa [a,b] using (P.ordinary x t).lex_deficit hn hk hlex

end KneserGrundy.Pairs
