module

public import Green24.Cross

@[expose] public section

namespace Green24

/-- Three times the positive excess over the rational allowance F. -/
def over (c u i : Nat) := 3*i + (c-u)*(c-u) - c*c

variable {C U V : List Int} {L M N : List Copy}

theorem selected_scaled (st : StrengthenedBelow (C.length+1))
    (nc : C.Nodup) (big : 8 ≤ C.length) (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N) :
    let c := C.length
    3*(L.length+M.length+N.length) + (c-U.length)*(c-U.length) +
      (c-V.length)*(c-V.length) ≤ 3*(c*c)+3 := by
  dsimp only
  obtain ⟨nd,good⟩ := join_external nl t a b
  by_cases h : 0 < U.length + V.length
  · have g := st C U V nc a.nw b.nw a.residue b.residue (by omega) (by omega) h _ nd good
    rw [List.length_append,List.length_append,bonus,if_neg (by omega)] at g
    have := remSq (C.length-U.length)
    have := remSq (C.length-V.length)
    omega
  · have u := List.eq_nil_of_length_eq_zero (show U.length = 0 by omega)
    have v := List.eq_nil_of_length_eq_zero (show V.length = 0 by omega)
    subst U V
    simp only [Fits,List.not_mem_nil,or_false] at good
    have bound := bound_internal (shorter (by omega) st) nc (by omega) nd good
    rw [List.length_append,List.length_append,K,if_neg (by omega)] at bound
    simp only [List.length_nil,Nat.sub_zero]
    unfold H at bound
    omega

/-- EXACT (9) after taking the maximum over the two weights. -/
theorem scaled_gain (st : StrengthenedBelow (C.length+1))
    (nc : C.Nodup) (big : 8 ≤ C.length) (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N) :
    3*L.length + over C.length U.length M.length +
      over C.length V.length N.length ≤ C.length*C.length+3 := by
  have ab := selected_scaled st nc big nl t a b
  have x := selected_scaled st nc big nl t a (External.empty C 2)
  have y := selected_scaled st nc big nl t (External.empty C 1) b
  have z := selected_scaled st nc big nl t (External.empty C 1) (External.empty C 2)
  simp only [List.length_nil,Nat.sub_zero] at x y z
  unfold over
  omega

variable {B : List Int} {P : List Copy}
def excess (P : List Copy) (p e : Int) (B W : List Int) :=
  over (major p B).length (major p W).length (block p e true true P).length

theorem Data.scaled (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (cp : 8 ≤ (major p B).length) (dp : 0 < (minor p B).length) :
    let c := (major p B).length
    let d := (minor p B).length
    3*cnt P 0 + excess P p 1 B U + excess P p 2 B V ≤
      c*c + 3 + 3*(K d + dot (major p B) (minor p B) + d*d/2) := by
  have s : (major p B).length + (minor p B).length = B.length := cut_length _ _
  have cs : StrengthenedBelow ((col p true B).length+1) :=
    shorter (by rw [col_true]; omega) st
  have ds : StrengthenedBelow (col p false B).length :=
    shorter (by rw [col_false]; omega) st
  have t := scaled_gain cs (D.nb.filter _) (by simpa using cp)
    (block_nd D p 0 true true) (fun _ h => block_inside D h)
    (block_external D p D.nu D.ru (fun _ => D.first))
    (block_external D p D.nv D.rv (fun _ => D.second))
  have q := bound_internal ds (D.nb.filter _) (by simpa using dp)
    (block_nd D p 0 false false) (fun _ h => block_inside D h)
  have a := cross_rows D p true false
  have b := cross_digits D p
  simp only [col_true,col_false] at t q a b
  dsimp only
  unfold excess
  rw [blocks P p 0]
  omega

/-- Complement of the finite regime (3). -/
def Large (c d : Nat) := 720 ≤ c*d ∨ (100*d ≤ c ∧ 250 ≤ c*d)

def rounding (c d : Nat) := if c < 100*d then 1800 else 600
def saving (c d : Nat) := if c < 100*d then 6*(c*d) else 3*(c*d)

/-- The error for the smaller column, in units of 1/1200. -/
theorem small_error (d : Nat) :
    1200*K d + 1200*(d*d/2) ≤ 1000*(d*d) + 1400 := by
  unfold K
  split
  · subst d; decide
  · unfold H; omega

theorem large_lower {c d : Nat} (order : d ≤ c) (reg : Large c d) : 8 ≤ c := by
  by_cases h : 8 ≤ c
  · exact h
  · have := Nat.mul_le_mul (show c ≤ 7 by omega) (show d ≤ 7 by omega)
    unfold Large at reg
    omega

theorem margin {c d : Nat} (reg : Large c d) (dp : 0 < d) :
    1200*K d + 1200*(d*d/2) + rounding c d < 1000*(d*d) + 6*(c*d) ∧
    1200*K d + 1200*(d*d/2) + 2*rounding c d < 1000*(d*d) + 2*saving c d := by
  have err := small_error d
  unfold Large at reg
  unfold rounding saving
  by_cases r : c < 100*d
  · rw [if_pos r,if_pos r]
    omega
  rw [if_neg r,if_neg r]
  rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with rfl|rfl|h
  · rw [show K 1 = 1 by rfl]; omega
  · rw [show K 2 = 2 by rfl]; omega
  · have := Nat.mul_le_mul (show 300 ≤ c by omega) h
    omega

/-- (8) after applying (6) and taking the larger of the two endpoint
weights. The terms in this definition are scaled by 1200. -/
def Charge (m c d l f g w x i : Nat) (paired : Bool) : Prop :=
  if paired then
    1200*x + 400*((m-w)*(m-w)) + 300*(d*d) + 600*l + 150*g + saving c d ≤
      400*(m*m) + 400*i + 400*(c*d) + 150*f + rounding c d
  else
    1200*x + 400*((m-w)*(m-w)) + 600*(d*d) + 1200*l + 6*(c*d) ≤
      400*(m*m) + 400*i + 800*(c*d) + rounding c d

theorem finish_large {m c d l f g u v x y i j t : Nat}
    (reg : Large c d) (dp : 0 < d) (sum : m = c+d)
    (internal : 3*t+i+j ≤ c*c+3+3*(K d+l+d*d/2))
    (charges :
      (Charge m c d l f g u x i false ∧ 3*(y+H (m-v)) ≤ m*m) ∨
      (Charge m c d l g f v y j false ∧ 3*(x+H (m-u)) ≤ m*m) ∨
      (Charge m c d l f g u x i true ∧ Charge m c d l g f v y j true)) :
    Budget m u v (t+x+y) := by
  have s : m*m = c*c + 2*(c*d) + d*d := by rw [sum]; grind
  obtain ⟨one,two⟩ := margin reg dp
  have hu : 3*H (m-u) ≤ (m-u)*(m-u) := by unfold H; omega
  have hv : 3*H (m-v) ≤ (m-v)*(m-v) := by unfold H; omega
  unfold Budget
  simp only [Charge,Bool.false_eq_true,if_false,if_true] at charges
  rcases charges with h|h|h <;> omega

def shifted (p e : Int) (B : List Int) : Nat :=
  let C := major p B
  let D := minor p B
  size C (e%3) * size D 0 + size C ((1+e)%3) * size D 1 + size C ((2+e)%3) * size D 2

def Paid (B W : List Int) (P : List Copy) (p e : Int) (both : Bool) :=
  Charge B.length (major p B).length (minor p B).length
    (dot (major p B) (minor p B)) (shifted p e B) (shifted p (3-e) B)
    W.length (cnt P e) (excess P p e B W) both

theorem Data.noncrit_cap (D : Data B U V P) {W : List Int} {e : Int} (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W)
    (nc : ¬Critical B.length (Total B) W.length (cnt P e)) :
    3*(cnt P e + H (B.length-W.length)) ≤ B.length*B.length := by
  have h := (D.outside_cap he toW).2
  have a : cnt P e ≤ 0 ∨ 0 < W.length := by
    by_cases hz : W.length = 0
    · rw [hz,Nat.mul_zero] at h; exact .inl h
    · omega
  have cap := (noncritical (total_le B) a nc).1
  unfold H at *
  omega

theorem Data.of_paid (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (dp : 0 < (minor p B).length)
    (ord : (minor p B).length ≤ (major p B).length)
    (reg : Large (major p B).length (minor p B).length)
    (pay₁ : Critical B.length (Total B) U.length (cnt P 1) → ∀ b, Paid B U P p 1 b)
    (pay₂ : Critical B.length (Total B) V.length (cnt P 2) → ∀ b, Paid B V P p 2 b) :
    Budget B.length U.length V.length P.length := by
  have h := D.scaled st p (large_lower ord reg) dp
  have s : B.length = (major p B).length + (minor p B).length := (cut_length B (parity p)).symm
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  by_cases a : Critical B.length (Total B) U.length (cnt P 1)
  · rw [← r]
    apply finish_large (f := shifted p 1 B) (g := shifted p 2 B) reg dp s h
    by_cases b : Critical B.length (Total B) V.length (cnt P 2)
    · exact .inr (.inr ⟨pay₁ a true,pay₂ b true⟩)
    · exact .inl ⟨pay₁ a false,D.noncrit_cap (.inr rfl) (fun _ => D.second) b⟩
  · by_cases b : Critical B.length (Total B) V.length (cnt P 2)
    · rw [← r]
      exact finish_large (f := shifted p 1 B) (g := shifted p 2 B) reg dp s h
        (.inr (.inl ⟨pay₂ b false,D.noncrit_cap (.inl rfl) (fun _ => D.first) a⟩))
    · exact D.quiet st (by have := large_lower ord reg; omega) a b

end Green24
