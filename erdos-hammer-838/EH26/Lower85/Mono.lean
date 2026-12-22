module

public import EH26.Lower85.Prod
public import EH26.Lower85.Shift

/-! Monotonicity of the phase product in the spacing. -/

@[expose] public section
namespace Count
open scoped Classical

variable {lo hi : Rel} {A : Nat}

def Forced (A : Nat) (lo hi : Rel) : Prop := ∀ i k, ¬ inside A i → hi i k → lo i k

/-! ### Exterior columns -/

theorem N_left (m : Mask lo hi) {i : Int} (f : ∀ k, hi i k → lo i k) (X : List Int)
    (le : ∀ j ∈ X, i ≤ j) (ks : List Int) : N lo hi (i::X) ks = N lo hi X ks := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [N_cons]
    by_cases h : hi i k
    · rw [if_pos h, if_pos (f k h)]; rfl
    · rw [if_neg h, if_neg (fun t => h (m.sub t)), Nat.zero_add, ih]
      cases X with
      | nil => simp
      | cons j X =>
        have no : ¬ hi j k := fun t => h (m.dhi (le j (by simp)) (Int.le_refl _) t)
        rw [N_cons, if_neg no, if_neg (fun t => no (m.sub t)), Nat.zero_add]

theorem N_forced (m : Mask lo hi) (ks : List Int) : ∀ X : List Int, X.Pairwise (· ≤ ·) →
    (∀ i ∈ X, ∀ k, hi i k → lo i k) → N lo hi X ks = 1 := by
  intro X
  induction X with
  | nil => intros; simp
  | cons i X ih =>
    intro s f
    rw [N_left m (f i (by simp)) X (List.pairwise_cons.mp s).1]
    exact ih (List.pairwise_cons.mp s).2 (fun j hj => f j (by simp [hj]))

theorem N_right (m : Mask lo hi) {i : Int} (f : ∀ k, hi i k → lo i k) :
    ∀ X ks : List Int, N lo hi (X ++ [i]) ks = N lo hi X ks := by
  apply corner
  · intro ks; exact N_left m f [] (by simp) ks
  · intro j X; simp
  · intro j X k ks a b
    simp only [List.cons_append] at a b ⊢
    rw [N_cons, N_cons, a, b]

theorem N_le_cons (m : Mask lo hi) {i : Int} (X : List Int)
    (le : ∀ j ∈ X, i ≤ j) (ks : List Int) : N lo hi X ks ≤ N lo hi (i::X) ks := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [N_cons]
    by_cases h : hi i k
    · rw [if_pos h]; omega
    · rw [if_neg h, if_neg (fun t => h (m.sub t)), Nat.zero_add]
      refine Nat.le_trans ?_ ih
      cases X with
      | nil => simp
      | cons j X =>
        have no : ¬ hi j k := fun t => h (m.dhi (le j (by simp)) (Int.le_refl _) t)
        rw [N_cons, if_neg no, if_neg (fun t => no (m.sub t)), Nat.zero_add]
        exact Nat.le_refl _

theorem N_le_right (m : Mask lo hi) (i : Int) :
    ∀ X ks : List Int, N lo hi X ks ≤ N lo hi (X ++ [i]) ks := by
  apply corner
  · intro ks; rw [N_nil]; exact N_pos m.sub _ _
  · intro j X; simp
  · intro j X k ks a b
    simp only [List.cons_append] at a b ⊢
    rw [N_cons, N_cons]
    apply Nat.add_le_add <;> split <;> omega

/-! ### Progressions -/

def prog (e r : Int) : Nat → List Int
  | 0 => []
  | b+1 => e :: prog (e+r) r b

theorem prog_mem {r : Int} (hr : 0 ≤ r) : ∀ b e x, x ∈ prog e r b → e ≤ x ∧ x ≤ e + b*r := by
  intro b
  induction b with
  | zero => intro e x h; simp [prog] at h
  | succ b ih =>
    intro e x h
    have p : 0 ≤ (b:Int)*r := Int.mul_nonneg (by omega) hr
    have q : ((b+1 : Nat):Int)*r = b*r + r := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [q]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih _ x h; omega

theorem prog_sorted {r : Int} (hr : 0 ≤ r) : ∀ b e, (prog e r b).Pairwise (· ≤ ·) := by
  intro b
  induction b with
  | zero => intro e; exact List.Pairwise.nil
  | succ b ih =>
    intro e
    exact List.pairwise_cons.mpr ⟨fun x h => by have := prog_mem hr b _ x h; omega, ih _⟩

theorem prog_sh (r d : Int) : ∀ b e, sh d (prog e r b) = prog (e+d) r b := by
  intro b
  induction b with
  | zero => intro e; rfl
  | succ b ih =>
    intro e
    show (e+d) :: sh d (prog (e+r) r b) = _
    rw [ih, prog, show e+r+d = e+d+r by omega]

theorem prog_snoc (r : Int) : ∀ b e, prog e r (b+1) = prog e r b ++ [e + b*r] := by
  intro b
  induction b with
  | zero => intro e; simp [prog]
  | succ b ih =>
    intro e
    rw [prog, ih, prog, List.cons_append]
    have q : ((b+1 : Nat):Int)*r = b*r + r := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [q, show e + r + b*r = e + (b*r + r) by omega]

section Extend
variable (m : Mask lo hi) (f : Forced A lo hi) (ks : List Int) {r : Int}
include m

theorem prog_le_right (e : Int) (b : Nat) : ∀ l, N lo hi (prog e r b) ks ≤ N lo hi (prog e r (b+l)) ks
  | 0 => Nat.le_refl _
  | l+1 => by
    refine Nat.le_trans (prog_le_right e b l) ?_
    rw [← Nat.add_assoc, prog_snoc]
    exact N_le_right m _ _ _

theorem prog_le_left (hr : 0 ≤ r) (e : Int) (b : Nat) :
    ∀ j : Nat, N lo hi (prog e r b) ks ≤ N lo hi (prog (e - j*r) r (b+j)) ks
  | 0 => by simp
  | j+1 => by
    refine Nat.le_trans (prog_le_left hr e b j) ?_
    have q : ((j+1 : Nat):Int)*r = j*r + r := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [← Nat.add_assoc, prog, q, show e - (j*r + r) + r = e - j*r by omega]
    exact N_le_cons m _ (fun x h => by have := prog_mem hr _ _ x h; omega) _

include f

theorem prog_eq_right (hr : 0 ≤ r) (e : Int) (b : Nat) (h : (A:Int) + 1 ≤ e + b*r) :
    ∀ l, N lo hi (prog e r (b+l)) ks = N lo hi (prog e r b) ks
  | 0 => rfl
  | l+1 => by
    rw [← Nat.add_assoc, prog_snoc, N_right m]
    · exact prog_eq_right hr e b h l
    · intro k
      apply f
      have p : 0 ≤ (l:Int)*r := Int.mul_nonneg (by omega) hr
      have q : ((b+l : Nat):Int)*r = b*r + l*r := by rw [Int.natCast_add, Int.add_mul]
      rw [q]; unfold inside; omega

theorem prog_eq_left (hr : 0 ≤ r) (e : Int) (he : e ≤ r) (b : Nat) :
    ∀ j : Nat, N lo hi (prog (e - j*r) r (b+j)) ks = N lo hi (prog e r b) ks
  | 0 => by simp
  | j+1 => by
    have q : ((j+1 : Nat):Int)*r = j*r + r := by rw [Int.natCast_add, Int.add_mul]; simp
    have p : 0 ≤ (j:Int)*r := Int.mul_nonneg (by omega) hr
    rw [← Nat.add_assoc, prog, q, show e - (j*r + r) + r = e - j*r by omega, N_left m]
    · exact prog_eq_left hr e he b j
    · intro k; apply f; unfold inside; omega
    · intro x h; have := prog_mem hr _ _ x h; omega
end Extend

/-! ### Opening the gaps one at a time, over a window of translates -/

section Window
variable (m : Mask lo hi) (f : Forced A lo hi) {ks : List Int}
  (sk : ks.Pairwise (fun a b => b ≤ a)) (w : Int) (n : Nat)
include m f sk

theorem gap (U V : List Int) (s : (U ++ V).Pairwise (· ≤ ·)) (s' : (U ++ sh 1 V).Pairwise (· ≤ ·))
    (h0 : ∀ x ∈ V, x + w ≤ 0) (h1 : ∀ x ∈ V, (A:Int) + 1 ≤ x + w + n) :
    pr n (fun τ => N lo hi (sh (w+τ) (U ++ V)) ks) ≤
      pr n (fun τ => N lo hi (sh (w+τ) (U ++ sh 1 V)) ks) := by
  let D : Nat → Nat := fun τ => N lo hi (sh (w+τ) V) ks
  have sV := (List.pairwise_append.mp s).2.1
  have ss : ∀ (d : Int) (X : List Int), X.Pairwise (· ≤ ·) → (sh d X).Pairwise (· ≤ ·) :=
    fun d X s => s.map _ (fun a b h => by omega)
  have step : ∀ τ < n, N lo hi (sh (w+τ) (U ++ V)) ks * D (τ+1) ≤
      N lo hi (sh (w+τ) (U ++ sh 1 V)) ks * D τ := by
    intro τ _
    have e : sh (w+τ) (sh 1 V) = sh 1 (sh (w+τ) V) := by
      unfold sh; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro x _; simp; omega
    have e' : sh (w+((τ+1 : Nat):Int)) V = sh 1 (sh (w+τ) V) := by
      unfold sh; rw [List.map_map]; apply List.map_congr_left; intro x _; simp; omega
    have a := ss (w+τ) _ s
    have b := ss (w+τ) _ s'
    simp only [D, e']
    simp only [sh, List.map_append] at a b ⊢
    simp only [sh] at e
    rw [e] at b ⊢
    exact N_suffix m (by decide) _ _ ks a b sk
  have p := pr_le n step
  rw [pr_mul, pr_mul] at p
  have d0 : D 0 = 1 := N_forced m ks _ (ss _ _ sV) (by
    intro i hi k
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    have := h0 x hx
    exact f _ k (by unfold inside; simp; omega))
  have dn : D n = 1 := N_forced m ks _ (ss _ _ sV) (by
    intro i hi k
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    have := h1 x hx
    exact f _ k (by unfold inside; omega))
  have t : pr n (fun τ => D (τ+1)) = pr n D := by
    have a := pr_shift D n
    rw [pr, d0, dn] at a; omega
  rw [t] at p
  exact Nat.le_of_mul_le_mul_right p (pr_pos n (fun i _ => N_pos m.sub _ _))

theorem gaps {r : Int} (hr : 0 ≤ r) (hn : (A:Int) + 1 ≤ w + n) : ∀ (b : Nat) (U : List Int) (e : Int),
    U.Pairwise (· ≤ ·) → (∀ u ∈ U, u ≤ e) → 0 ≤ e → e + b*(r+1) + w ≤ 0 →
    pr n (fun τ => N lo hi (sh (w+τ) (U ++ prog e r b)) ks) ≤
      pr n (fun τ => N lo hi (sh (w+τ) (U ++ prog e (r+1) b)) ks) := by
  intro b
  induction b with
  | zero => intro U e _ _ _ _; exact Nat.le_refl _
  | succ b ih =>
    intro U e sU le e0 room
    have q : ((b+1 : Nat):Int)*(r+1) = b*(r+1) + (r+1) := by rw [Int.natCast_add, Int.add_mul]; simp
    have q' : (b:Int)*(r+1) = b*r + b := by rw [Int.mul_add]; simp
    rw [q] at room
    have sU' : (U ++ [e]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      exact ⟨sU, by simp, fun a ha b hb => by simp at hb; subst hb; exact le a ha⟩
    have le' : ∀ u ∈ U ++ [e], u ≤ e := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact le u h
      · simp at h; omega
    have srt : ∀ e', e ≤ e' → ((U ++ [e]) ++ prog e' r b).Pairwise (· ≤ ·) := by
      intro e' h
      rw [List.pairwise_append]
      refine ⟨sU', prog_sorted hr _ _, fun a ha x hx => ?_⟩
      have := le' a ha
      have := prog_mem hr _ _ x hx
      omega
    have g := gap m f sk w n (U ++ [e]) (prog (e+r) r b) (srt _ (by omega))
      (by rw [prog_sh]; exact srt _ (by omega))
      (fun x hx => by have := prog_mem hr _ _ x hx; omega)
      (fun x hx => by have := prog_mem hr _ _ x hx; omega)
    rw [prog_sh] at g
    have h := ih (U ++ [e]) (e+r+1) sU' (fun u hu => by have := le' u hu; omega) (by omega) (by omega)
    have j := Nat.le_trans g h
    simp only [List.append_assoc, List.singleton_append] at j
    simp only [prog, ← Int.add_assoc]
    exact j
end Window

/-- Columns of spacing r and phase s, covering [1,A]. -/
def cols (A r s : Nat) : List Int := prog ((s:Int) - r) r (A+2)

theorem cols_mono (m : Mask lo hi) (f : Forced A lo hi) {ks : List Int}
    (sk : ks.Pairwise (fun a b => b ≤ a)) (r : Nat) (hr : 1 ≤ r) :
    pr r (fun s => N lo hi (cols A r s) ks) ≤ pr (r+1) (fun s => N lo hi (cols A (r+1) s) ks) := by
  have pos : ∀ X, 0 < N lo hi X ks := fun X => N_pos m.sub _ _
  apply pow_limit (c := 2*A+3) (pr_pos _ (fun _ _ => pos _))
  intro q
  let M := q + A + 2
  let n := (M+A+1)*(r+1)
  let w : Int := -((M*(r+1) : Nat) : Int)
  have wn : w + n = (((A+1)*(r+1) : Nat) : Int) := by
    have : n = M*(r+1) + (A+1)*(r+1) := by simp only [n]; rw [← Nat.add_mul]; rfl
    simp only [w]; omega
  have hA : A + 1 ≤ (A+1)*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
  have g := gaps m f sk w n (r := (r:Int)) (by omega) (by omega) M [] 0 List.Pairwise.nil
    (by simp) (by omega) (by
      have t : ((M*(r+1) : Nat):Int) = (M:Int)*((r:Int)+1) := by rw [Int.natCast_mul]; simp
      simp only [w]; omega)
  simp only [List.nil_append, prog_sh, Int.zero_add] at g
  -- lower bound of the left side
  have low : (pr r (fun s => N lo hi (cols A r s) ks))^q ≤
      pr n (fun τ => N lo hi (prog (w+τ) r M) ks) := by
    have qr : q*r ≤ M*(r+1) := Nat.mul_le_mul (by simp only [M]; omega) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, n = (M*(r+1) - q*r) + (q*r + c) := by
      refine ⟨(A+1)*(r+1), ?_⟩
      have : n = M*(r+1) + (A+1)*(r+1) := by simp only [n]; rw [← Nat.add_mul]; rfl
      omega
    rw [hc, pr_append, pr_append, pr_blocks, ← pr_const]
    have z : ∀ x y : Nat, 0 < x → 0 < y → ∀ v, v ≤ v * y ∧ v ≤ x * v := fun x y hx hy v =>
      ⟨Nat.le_mul_of_pos_right _ hy, Nat.le_mul_of_pos_left _ hx⟩
    refine Nat.le_trans ?_ (z _ 1 (pr_pos _ (fun _ _ => pos _)) (by decide) _).2
    refine Nat.le_trans ?_ (z 1 _ (by decide) (pr_pos _ (fun _ _ => pos _)) _).1
    apply pr_le
    intro k hk
    apply pr_le
    intro s hs
    obtain ⟨j, rfl⟩ : ∃ j, q = k + j + 1 := ⟨q-k-1, by omega⟩
    have e : w + ((M*(r+1) - (k+j+1)*r + (k*r+s) : Nat) : Int) = ((s:Int) - r) - (j:Int)*r := by
      have : (k+j+1)*r = k*r + j*r + r := by simp [Nat.add_mul]
      have u : ((j*r : Nat):Int) = (j:Int)*r := Int.natCast_mul _ _
      simp only [w]; omega
    rw [e, show M = (A+2+(k+1)) + j by simp only [M]; omega,
      prog_eq_left m f ks (by omega) _ (by omega), prog_eq_right m f ks (by omega)]
    · exact Nat.le_refl _
    · have u : ((A+2 : Nat):Int)*r = (A:Int)*r + r + r := by
        rw [Int.natCast_add, Int.add_mul]; simp; omega
      have v : (A:Int) ≤ A*r := by
        have := Nat.le_mul_of_pos_right A hr
        have t : ((A*r : Nat):Int) = (A:Int)*r := Int.natCast_mul _ _
        omega
      omega
  -- upper bound of the right side
  have up : pr n (fun τ => N lo hi (prog (w+τ) ((r:Int)+1) M) ks) ≤
      (pr (r+1) (fun s => N lo hi (cols A (r+1) s) ks))^(q+(2*A+3)) := by
    rw [show q+(2*A+3) = M+A+1 by simp only [M]; omega]
    simp only [n]
    rw [pr_blocks, ← pr_const]
    apply pr_le
    intro k _
    apply pr_le
    intro s hs
    have r1 : ((r+1 : Nat):Int) = (r:Int)+1 := by omega
    have fin : ∀ l, N lo hi (prog ((s:Int) - (r+1:Nat)) (r+1:Nat) (A+2+l)) ks = N lo hi (cols A (r+1) s) ks := by
      intro l
      apply prog_eq_right m f ks (by omega)
      have u : ((A+2 : Nat):Int)*(r+1:Nat) = (A:Int)*(r+1:Nat) + (r+1:Nat) + (r+1:Nat) := by
        rw [Int.natCast_add, Int.add_mul]; simp; omega
      have v : (A:Int) ≤ A*(r+1:Nat) := by
        have := Nat.le_mul_of_pos_right A (show 0 < r+1 by omega)
        have t : ((A*(r+1) : Nat):Int) = (A:Int)*(r+1:Nat) := Int.natCast_mul _ _
        omega
      omega
    rw [← r1]
    by_cases c : k < M
    · obtain ⟨j, hj⟩ : ∃ j, M = k + j + 1 := ⟨M-k-1, by omega⟩
      have e : w + ((k*(r+1)+s : Nat) : Int) = ((s:Int) - (r+1:Nat)) - (j:Int)*(r+1:Nat) := by
        have : M*(r+1) = k*(r+1) + j*(r+1) + (r+1) := by rw [hj]; simp [Nat.add_mul]
        have u : ((j*(r+1) : Nat):Int) = (j:Int)*(r+1:Nat) := Int.natCast_mul _ _
        simp only [w]; omega
      rw [e]
      refine Nat.le_trans (prog_le_right m ks _ M (A+2+j)) ?_
      rw [show M + (A+2+j) = (A+2+M)+j by omega, prog_eq_left m f ks (by omega) _ (by omega), fin]
      exact Nat.le_refl _
    · obtain ⟨j, hj⟩ : ∃ j, k = M + j := ⟨k-M, by omega⟩
      refine Nat.le_trans (prog_le_left m ks (by omega) _ M (j+1)) ?_
      have e : w + ((k*(r+1)+s : Nat) : Int) - ((j+1 : Nat):Int)*(r+1:Nat) = (s:Int) - (r+1:Nat) := by
        have : k*(r+1) = M*(r+1) + j*(r+1) := by rw [hj, Nat.add_mul]
        have u : ((j*(r+1) : Nat):Int) = (j:Int)*(r+1:Nat) := Int.natCast_mul _ _
        have v : ((j+1 : Nat):Int)*(r+1:Nat) = (j:Int)*(r+1:Nat) + (r+1:Nat) := by
          rw [Int.natCast_add, Int.add_mul]; simp
        simp only [w]; omega
      rw [e]
      refine Nat.le_trans (prog_le_right m ks _ _ (A+2)) ?_
      rw [show M + (j+1) + (A+2) = A+2+(M+(j+1)) by omega, fin]
      exact Nat.le_refl _
  exact Nat.le_trans low (Nat.le_trans g up)

end Count
