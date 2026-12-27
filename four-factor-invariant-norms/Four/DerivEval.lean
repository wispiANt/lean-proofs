module

public import Four.DerivPSD

@[expose] public section

open Finset UI4.Gram UI4.Gram.Tree
namespace UI4.Deriv
noncomputable section

abbrev Values := ℕ → ℝ
def eval (w : Values) (t : Form) := (t.map fun x => (x.2 : ℝ) * w x.1).sum
@[simp] lemma eval_append (w : Values) (a b : Form) :
    eval w (a ++ b) = eval w a + eval w b := by simp [eval]
@[simp] lemma eval_scale (w : Values) (s : ℤ) (t : Form) :
    eval w (scale s t) = s * eval w t := by
  induction t with
  | nil => simp [scale,eval]
  | cons a t ih =>
    simp only [scale,eval,List.map_cons,List.sum_cons,Int.cast_mul,mul_add,mul_assoc] at *
    rw [ih]
@[simp] lemma eval_diff (w : Values) (a b : Form) :
    eval w (diff a b) = eval w a - eval w b := by simp [diff,sub_eq_add_neg]
@[simp] lemma eval_combine (w : Values) (a b : Sym) (s : ℤ) (i j : ℕ) :
    eval w (combine a b s i j) = eval w (a i j) + s * eval w (b i j) := by simp [combine]
lemma eval_range (w : Values) (d : ℕ) (f : ℕ → Form) :
    eval w ((List.range d).flatMap f) = ∑ i ∈ range d, eval w (f i) := by
  induction d with
  | zero => simp [eval]
  | succ d ih => simp [List.range_succ,sum_range_succ,ih]

def treeVal (w : Values) : Tree → ℝ
  | empty => 0
  | node x l r => (x:ℝ) * w 0 + treeVal (fun i => w (2*i)) l +
      treeVal (fun i => w (2*i+1)) r

lemma blank_zero (w : Values) {t : Tree} (h : blank t = true) : treeVal w t = 0 := by
  induction t generalizing w with
  | empty => rfl
  | node x l r il ir =>
    simp only [blank,Bool.and_eq_true,beq_iff_eq] at h
    simp [treeVal,h.1.1,il _ h.1.2,ir _ h.2]

lemma insert_sum (n : ℕ) (w : Values) (i : ℕ) (hi : i < 2^n) (z : ℤ) (t : Tree) :
    treeVal w (Gram.insert n i z t) = z * w i + treeVal w t := by
  induction n generalizing w i t with
  | zero =>
    have : i = 0 := by simp at hi; exact hi
    subst i
    cases t <;> simp [Gram.insert,treeVal,add_mul,add_assoc,add_comm]
  | succ n ih =>
    rw [pow_succ] at hi
    have e := ih (fun j => w (2*j)) (i/2) (by omega)
    have o := ih (fun j => w (2*j+1)) (i/2) (by omega)
    cases t <;> simp only [Gram.insert,beq_iff_eq] <;> split <;>
      simp only [treeVal,e,o,Int.cast_zero,zero_mul] <;>
      first | (rw [show 2*(i/2) = i by omega]; ring) |
              (rw [show 2*(i/2)+1 = i by omega]; ring)

lemma fold_sum (w : Values) (t : Form) (h : t.all (fun x => x.1 < 1024) = true) :
    treeVal w (t.foldr (fun x a => Gram.insert 10 x.1 x.2 a) empty) = eval w t := by
  induction t with
  | nil => simp [eval,treeVal]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.foldr_cons,insert_sum _ _ _ h.1,ih h.2]
    simp [eval]

abbrev Row := ℕ × (ℕ → Form)
abbrev Block := ℕ × ℕ × Sym

def zeroRows (w : Values) (rows : List Row) :=
  ∀ z ∈ rows, ∀ i < z.1, eval w (z.2 i) = 0

lemma rows_sound (w : Values) {rows : List Row} {raw : List ℤ} {t : Form}
    (h : zeroRows w rows) (ok : checkRows t rows raw = true) : eval w t = 0 := by
  induction rows generalizing raw t with
  | nil =>
    simp only [checkRows,Bool.and_eq_true] at ok
    rw [← fold_sum w t ok.1.2]
    exact blank_zero _ ok.2
  | cons z zs ih =>
    rcases z with ⟨d,f⟩
    simp only [checkRows,Bool.and_eq_true] at ok
    have e := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) ok.2
    rw [eval_append,eval_range,sum_eq_zero] at e
    · simpa using e
    intro i hi
    rw [eval_scale,h (d,f) (List.mem_cons_self ..) i (mem_range.mp hi),mul_zero]

def decoded (w : Values) (m : Sym) : RMat := fun i j => eval w (m i j)
def off (k : ℕ) := if k == 0 then 0 else 1
def adjusted (w : Values) (k : ℕ) (m : Sym) : RMat :=
  fun x y =>
    let i := x + off k
    let j := y + off k
    let b := i ≤ k && off k == 1
    let c := j ≤ k && off k == 1
    let f := if b then diff (m i j) (m 0 j) else m i j
    let g := if c then diff f (m i 0) else f
    eval w (if b && c then g ++ m 0 0 else g)

lemma eval_gram (w : Values) (d k : ℕ) (m : Sym) (A : Table) :
    eval w (gram d k m A) = dot (d-off k) A (adjusted w k m) := by
  simp only [gram,dot,adjusted,off,entry,eval_range,eval_scale]
  rfl

@[simp] lemma adjusted_zero (w : Values) (m : Sym) :
    adjusted w 0 m = decoded w m := by
  funext i j
  simp [adjusted,off,decoded]

lemma adjusted_psd (w : Values) {d k : ℕ} {m : Sym} (h : PSD d (decoded w m)) :
    PSD (d-off k) (adjusted w k m) := by
  cases k with
  | zero => rw [adjusted_zero]; exact h
  | succ k =>
    cases d with
    | zero => intro f; simp
    | succ d =>
      change PSD d _
      apply (h.diff (fun i => if i+1 ≤ k+1 then 1 else 0)).congr
      intro i _ j _
      by_cases hi : i+1 ≤ k+1 <;> by_cases hj : j+1 ≤ k+1 <;>
        simp only [hi,hj,adjusted,decoded,off,beq_iff_eq,decide_eq_true_eq,
          Bool.and_eq_true,Nat.succ_ne_zero,ite_true,ite_false,eval_diff,eval_append,
          and_self,false_and,and_false,one_mul,mul_one,mul_zero,zero_mul,sub_zero,add_zero]

def valid (w : Values) (blocks : List Block) :=
  ∀ z ∈ blocks, PSD z.1 (decoded w z.2.2)
def killed (w : Values) (blocks : List Block) :=
  ∀ z ∈ blocks, ∀ g, q (z.1-off z.2.1) (adjusted w z.2.1 z.2.2) g = 0

lemma blocks_sound (w : Values) {rows : List Row} {blocks : List Block} {raw : List ℤ}
    {t : Form} (h : zeroRows w rows) (p : valid w blocks)
    (ok : blocksOK rows blocks raw t = true) :
    eval w t ≤ 0 ∧ (eval w t = 0 → killed w blocks) := by
  induction blocks generalizing raw t with
  | nil =>
    rw [rows_sound w h (by simpa [blocksOK] using ok : checkRows t rows raw = true)]
    simp [killed]
  | cons z zs ih =>
    rcases z with ⟨d,k,m⟩
    simp only [blocksOK,Bool.and_eq_true] at ok
    have a := adjusted_psd w (k := k) (p (d,k,m) (List.mem_cons_self ..))
    obtain ⟨b,c⟩ := pivot_sound (good_matrix _ _) a ok.1.2
    obtain ⟨u,v⟩ := ih (fun z hz => p z (List.mem_cons_of_mem _ hz)) ok.2
    rw [eval_append,eval_gram] at u v
    simp only [off] at b c u v
    refine ⟨by linarith only [b,u],fun e z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact c (by linarith only [b,e,u])
    · exact v (by linarith only [b,e,u]) z hz

theorem verify_sound (w : Values) {rows : List Row} {blocks : List Block}
    {data : List ℤ × ℤ} {t : Form} (h : zeroRows w rows) (p : valid w blocks)
    (ok : verify data blocks rows t = true) :
    0 ≤ eval w t ∧ (eval w t = 0 → killed w blocks) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b⟩ := blocks_sound w h p ok.2
  rw [eval_scale,Int.cast_neg,neg_mul,neg_nonpos] at a
  have hp : 0 < (data.2 : ℝ) := by exact_mod_cast ok.1
  exact ⟨nonneg_of_mul_nonneg_right a hp,fun e => b (by simp [e])⟩

def encode (g : ℕ → RMat) : Values := fun k => g (k/100) ((k%100)/10) (k%10)

lemma decode (g : ℕ → RMat) (k : ℕ) (h : Symm (g k)) (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    eval (encode g) (sym k i j) = g k i j := by
  simp only [eval,sym,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,
    one_mul,add_zero,encode]
  rw [show (100*k+10*min i j+max i j)/100 = k by omega,
      show ((100*k+10*min i j+max i j)%100)/10 = min i j by omega,
      show (100*k+10*min i j+max i j)%10 = max i j by omega]
  rcases le_total i j with a|a
  · rw [min_eq_left a,max_eq_right a]
  · rw [min_eq_right a,max_eq_left a,h]

lemma killed_diag {d : ℕ} {M : RMat} (hd : 0 < d) (kill : ∀ g, q d M g = 0) :
    M 0 0 = 0 := by
  simpa [q,ite_mul,mem_range,hd] using kill (fun i => if i = 0 then 1 else 0)
