module

public import Myers.Reduction

@[expose] public section

/-! Soundness of the finite check for length five.
The indices of the two prefix sums are zero-based. -/
namespace Myers.K4

def J (x : ℕ) : ℕ → ℕ
  | 0 => 1 - x
  | i+1 => J x i + ((i+1+2).choose 2 - x)
def H (x : ℕ) : ℕ → ℕ
  | 0 => J x 0
  | i+1 => H x i + J x (i+1)

theorem H_eq (x h) : H x h = Heven 2 x h := by
  have e (i) : J x i = P (fun r => R 2 r - x) i := by
    induction i with
    | zero => rw [J, P_zero, R, w_choose]; rfl
    | succ i ih => rw [J, P_succ, ih, R, w_choose]
  change H x h = P (P (fun r => R 2 r - x)) h
  induction h with
  | zero => rw [H, P_zero, e]
  | succ h ih => rw [H, P_succ, ih, e]

/-- the table of `H`, so that the kernel evaluates each value once -/
def ok (D cap : ℕ) (T : List ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (List.range (cap+1)).all fun a => (List.range (a+1)).all fun b => (List.range (cap+1-a)).all fun c' => (List.range (cap+1-b)).all fun d' =>
    bif Nat.ble D (a*(a+c') + b*(b+d') + T.getD (a+b) 0 + T.getD (a+b+c') 0 + T.getD (a+b+c'+d') 0 + T.getD (a+b+d') 0) then true
    else Nat.beq a e.1 && Nat.beq b e.2.1 && Nat.beq (a+c') e.2.2.1 && Nat.beq (b+d') e.2.2.2
def tab (h cap : ℕ) : List ℕ := (List.range (2*cap+1)).map (fun x => H x h)
theorem q6 : ok 15 6 (tab 2 6) (2,1,2,4) = true := by decide +kernel
theorem q7 : ok 35 10 (tab 3 10) (3,3,3,3) = true := by decide +kernel
theorem q8 : ok 70 15 (tab 4 15) (5,1,5,10) = true := by decide +kernel

def cost (h a b c d : ℕ) :=
  a*c + b*d + H (a+b) h + H (b+c) h + H (c+d) h + H (d+a) h

theorem checked {D cap h a b c d : ℕ} {e : ℕ × ℕ × ℕ × ℕ}
    (hok : ok D cap (tab h cap) e = true)
    (hba : b ≤ a) (hac : a ≤ c) (hbd : b ≤ d) (hc : c ≤ cap) (hd : d ≤ cap)
    (hbad : cost h a b c d < D) : (a,b,c,d) = e := by
  simp only [ok, List.all_eq_true, List.mem_range] at hok
  specialize hok a (by omega) b (by omega) (c-a) (by omega) (d-b) (by omega)
  have lookup (x : ℕ) (hx : x ≤ 2*cap) : (tab h cap).getD x 0 = H x h := by
    rw [List.getD_eq_getElem _ _ (by simp [tab]; omega)]
    simp [tab]
  rw [lookup _ (by omega), lookup _ (by omega), lookup _ (by omega), lookup _ (by omega),
    show a+b+(c-a)+(d-b)=c+d by omega, show a+b+(c-a)=b+c by omega,
    show a+b+(d-b)=d+a by omega, Nat.add_sub_of_le hac, Nat.add_sub_of_le hbd] at hok
  have no : Nat.ble D (cost h a b c d) = false := by
    exact Bool.eq_false_iff.mpr (fun e => hbad.not_ge (Nat.ble_eq.mp e))
  unfold cost at no
  rw [no] at hok
  simpa only [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, and_assoc, Prod.ext_iff] using hok

/-- Index of the threshold of a tie, for the three possible sums. -/
def idx (m : ℕ) := if m = 3 then 1 else if m = 6 then 2 else 4

/-- A lower bound on the number of support points for a quadrant with p pairs. -/
def need (p : ℕ) := if p ≤ 1 then 2 else if p ≤ 4 then 3 else if p ≤ 9 then 4 else 5

def tied (h m : ℕ) := idx m ≤ h ∧ m = (idx m + 2).choose 2
def room (m : ℕ) := 2 * idx m + 5

structure Bad (h a b c d : ℕ) : Prop where
  loss : (h+4).choose 4 ≤ cost h a b c d + 1
  pos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d
  ties : tied h (a+b) ∧ tied h (b+c) ∧ tied h (c+d) ∧ tied h (d+a)
  gap : room (a+b) + room (b+c) + room (c+d) + room (d+a) + 1 <
    4*(h+4) + need a + need b + need c + need d

def cap (h : ℕ) := (h+2).choose 2

private theorem clipped (x y h : ℕ) :
    H (min x (cap h) + min y (cap h)) h = H (x+y) h := by
  rw [H_eq, H_eq]
  have e (i) (hi : i ≤ h) :
      R 2 i - (min x (cap h) + min y (cap h)) = R 2 i - (x+y) := by
    have le : R 2 i ≤ cap h := by
      rw [R, w_choose]; exact Nat.choose_le_choose _ (by omega)
    omega
  exact le_antisymm (Pit_mono' (fun i hi => (e i hi).le) 2)
    (Pit_mono' (fun i hi => (e i hi).ge) 2)

private theorem sorted {h a b c d : ℕ} (hh : 2 ≤ h ∧ h ≤ 4)
    (hba : b ≤ a) (hac : a ≤ c) (hbd : b ≤ d)
    (hb : cost h a b c d < (h+4).choose 4) : Bad h a b c d := by
  have hb' : cost h (min a (cap h)) (min b (cap h)) (min c (cap h)) (min d (cap h)) <
      (h+4).choose 4 := by
    apply lt_of_le_of_lt _ hb
    simp only [cost, clipped]
    gcongr <;> exact min_le_left _ _
  have h1 := min_le_min_right (cap h) hba
  have h2 := min_le_min_right (cap h) hac
  have h3 := min_le_min_right (cap h) hbd
  rcases show h = 2 ∨ h = 3 ∨ h = 4 by omega with rfl | rfl | rfl
  · have e := checked q6 h1 h2 h3 (min_le_right _ _) (min_le_right _ _) hb'
    norm_num [cap, Nat.choose] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 4 := by omega
    constructor <;> (try unfold tied) <;> decide
  · have e := checked q7 h1 h2 h3 (min_le_right _ _) (min_le_right _ _) hb'
    norm_num [cap, Nat.choose] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by omega
    constructor <;> (try unfold tied) <;> decide
  · have e := checked q8 h1 h2 h3 (min_le_right _ _) (min_le_right _ _) hb'
    norm_num [cap, Nat.choose] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 5 ∧ b = 1 ∧ c = 5 ∧ d = 10 := by omega
    constructor <;> (try unfold tied) <;> decide

private def Works (h a b c d : ℕ) := cost h a b c d < (h+4).choose 4 → Bad h a b c d

private theorem ac {h a b c d} (e : Works h c b a d) : Works h a b c d := by
  have eq : cost h c b a d = cost h a b c d := by unfold cost; ac_rfl
  intro hb
  obtain ⟨l, p, t, g⟩ := e (eq.trans_lt hb)
  rw [eq] at l
  exact ⟨l, by tauto, by simp only [add_comm c b, add_comm b a, add_comm a d, add_comm d c] at t; tauto,
    by simp only [add_comm c b, add_comm b a, add_comm a d, add_comm d c] at g; omega⟩

private theorem bd {h a b c d} (e : Works h a d c b) : Works h a b c d := by
  have eq : cost h a d c b = cost h a b c d := by unfold cost; ac_rfl
  intro hb
  obtain ⟨l, p, t, g⟩ := e (eq.trans_lt hb)
  rw [eq] at l
  exact ⟨l, by tauto, by simp only [add_comm a d, add_comm d c, add_comm c b, add_comm b a] at t; tauto,
    by simp only [add_comm a d, add_comm d c, add_comm c b, add_comm b a] at g; omega⟩

private theorem both {h a b c d} (e : Works h b a d c) : Works h a b c d := by
  have eq : cost h b a d c = cost h a b c d := by unfold cost; ac_rfl
  intro hb
  obtain ⟨l, p, t, g⟩ := e (eq.trans_lt hb)
  rw [eq] at l
  exact ⟨l, by tauto, by simp only [add_comm b a, add_comm a d, add_comm d c, add_comm c b] at t; tauto,
    by simp only [add_comm b a, add_comm a d, add_comm d c, add_comm c b] at g; omega⟩

theorem classify {h a b c d : ℕ} (hh : 2 ≤ h ∧ h ≤ 4)
    (hb : cost h a b c d < (h+4).choose 4) : Bad h a b c d := by
  suffices all : ∀ a b c d : ℕ, Works h a b c d from all a b c d hb
  have step {a b c d} (hac : a ≤ c) (hbd : b ≤ d) : Works h a b c d := by
    rcases le_total b a with e | e
    · exact sorted hh e hac hbd
    · exact both (sorted hh e hbd hac)
  intro a b c d
  rcases le_total a c with e | e <;> rcases le_total b d with f | f
  · exact step e f
  · exact bd (step e f)
  · exact ac (step e f)
  · exact ac (bd (step e f))

end Myers.K4
