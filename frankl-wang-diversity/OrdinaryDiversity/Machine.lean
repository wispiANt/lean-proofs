module

public import OrdinaryDiversity.Range
public import OrdinaryDiversity.Intervals

@[expose] public section

/-! Soundness of the compact replay control flow. The data d,b are real
densities multiplied by S. Each bin retains the same interval for b(n/4)
and stores a changing lower bound on the current b(t). -/
namespace FranklWang.Replay

def initial (n : ℕ) := frac (f2 (n/4)) (f2 (n-1))
def cutoff (n t : ℕ) := frac (f3 t*(4*n-3*t-7)) (f4 (n-1))
def threshold (n t : ℕ) := frac (f2 (t-1)*(3*n-2*t-6)) (f3 (n-2))

structure Trajectory (n : ℕ) (d b : ℕ → ℝ) : Prop where
  start : ((initial n).l : ℝ) ≤ d (n/4)
  top : b (n/4) ≤ S
  avg : ∀ t, n/4 ≤ t → t ≤ (n+1)/2 → d t ≤ b t
  mono : ∀ t, n/4 ≤ t → 2*t < n → b t ≤ b (t+1)
  ekr : ∀ t, n/4 ≤ t → 2*t ≤ n → b t * n ≤ (S : ℝ) * t
  odd : n%2 = 1 → b (n/2+1) + b (n/2) ≤ S

structure Advances (n : ℕ) (d b : ℕ → ℝ) : Prop where
  limit : ∀ t x : ℕ, n/4 ≤ t → 2*t < n → (x : ℝ) ≤ d t →
    lt (cutoff n t) (dot x) = true → lt (threshold n t) (dot x) = false
  deletion : ∀ t x y : ℕ, n/4 ≤ t → 2*t < n → (x : ℝ) ≤ d t →
    lt (cutoff n t) (dot x) = true → (threshold n t).ok = true → x ≤ (threshold n t).l →
    advance (n-1) t x y ((threshold n t - dot x)*frac (n-1) (n-1-t)) (50 ≤ n) = true →
    (y : ℝ) ≤ d (t+1)
  whole : ∀ t x w y : ℕ, n/4 ≤ t → 2*t < n → (x : ℝ) ≤ d t →
    lt (cutoff n t) (dot x) = true → x ≤ w → w ≤ S → (w : ℝ) ≤ b t →
    advance n t w y (dot (w-x)*frac n t) (50 ≤ n) = true → (y : ℝ) ≤ b (t+1)
  rate : ∀ t l h : ℕ, 50 ≤ n → 3*n ≤ 8*t → t < n/2 →
    0 < l → (initial n).h < h → h < S →
    (l : ℝ) ≤ b (n/4) → b (n/4) ≤ h →
    (growth n (n/4) t l h (initial n)).ok = true →
    ((growth n (n/4) t l h (initial n)).l : ℝ) ≤ b (t+1) - b t

variable {n t x y : ℕ} {d b : ℕ → ℝ}

def Live (n t : ℕ) (b : ℕ → ℝ) (j : Bin) : Prop :=
  (j.low : ℝ) ≤ b (n/4) ∧ b (n/4) ≤ j.high ∧ (j.b : ℝ) ≤ b t ∧
  0 < j.low ∧ (initial n).h < j.high

private theorem survives (data : Trajectory n d b) (hs : n/4 ≤ t) (ht : 2*t < n)
    (hx : (x : ℝ) ≤ b t) (hy : (y : ℝ) ≤ b (t+1)) : killed n t x y = false := by
  unfold killed
  split
  · next h =>
    have g := (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg n)).trans
      (data.ekr (t+1) (by omega) (by omega))
    have : y*n ≤ S*(t+1) := by exact_mod_cast g
    simp [Nat.not_lt.mpr this]
  next h =>
    have eq : t = n/2 := by omega
    subst t
    have g := (add_le_add hy hx).trans (data.odd (by omega))
    have : y+x ≤ S := by exact_mod_cast g
    simp [Nat.not_lt.mpr this]

private def extra (n t : ℕ) (j : Bin) :=
  if 50 ≤ n && 3*n ≤ 8*t && t < n/2 && j.high < S then
    growth n (n/4) t j.low j.high (initial n) else dot 0

private theorem preliminary (data : Trajectory n d b) (ls : Advances n d b)
    (hs : n/4 ≤ t) (ht : 2*t < n) (hy : (y : ℝ) ≤ d (t+1))
    {j : Bin} (hj : Live n t b j) (ok : (extra n t j).ok = true) :
    ((max (j.b+(extra n t j).l) y : ℕ) : ℝ) ≤ b (t+1) := by
  have hg : ((extra n t j).l : ℝ) ≤ b (t+1)-b t := by
    unfold extra at ok ⊢
    split at ok <;> rename_i h <;> first | rw [ite_eq_left h] | rw [ite_eq_right h]
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ls.rate t _ _ h.1.1.1 h.1.1.2 h.1.2 hj.2.2.2.1 hj.2.2.2.2 h.2 hj.1 hj.2.1 ok
    · change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      exact sub_nonneg.mpr (data.mono t hs ht)
  rw [Nat.cast_max,Nat.cast_add]
  exact max_le (by linarith [hj.2.2.1]) (hy.trans (data.avg _ (by omega) (by omega)))

private theorem from_guard {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {a : α}
    (h : ((guard p : Option Unit) >>= f) = some a) : p ∧ f () = some a := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard,hp] using h⟩
  simp [guard,hp] at h

private theorem live_step (data : Trajectory n d b) (ls : Advances n d b)
    (hs : n/4 ≤ t) (ht : 2*t < n) (hx : (x : ℝ) ≤ d t) (hy : (y : ℝ) ≤ d (t+1))
    (hD : lt (cutoff n t) (dot x) = true)
    {js js' : List Bin} {ps ps' : List Nat}
    (runok : stepBins n t x y (initial n) js ps = some (js',ps'))
    (live : ∃ j ∈ js, Live n t b j) : ∃ j ∈ js', Live n (t+1) b j := by
  induction js generalizing js' ps ps' with
  | nil => simp at live
  | cons j js ih =>
    let z := max (j.b+(extra n t j).l) y
    rw [stepBins] at runok
    obtain ⟨guard₁,r₁⟩ := from_guard runok
    obtain ⟨guard₂,r₂⟩ := from_guard r₁
    simp only [Bool.and_eq_true,decide_eq_true_eq] at guard₁
    change (extra n t j).ok = true at guard₂
    let pass := fun h => preliminary data ls hs ht hy (j := j) h guard₂
    rw [← extra.eq_def n t j] at r₂
    dsimp only at r₂
    split at r₂
    · next hk =>
      apply ih r₂
      obtain ⟨l,hmem,hl⟩ := live
      rcases List.mem_cons.mp hmem with eq | h
      · subst l
        exact False.elim (Bool.false_ne_true ((survives data hs ht hl.2.2.1 (pass hl)).symm.trans hk))
      exact ⟨l,h,hl⟩
    cases ps with
    | nil => contradiction
    | cons p qs =>
      obtain ⟨adv,r₃⟩ := from_guard r₂
      obtain ⟨⟨ks,rs⟩,tail,r₄⟩ := Option.bind_eq_some_iff.mp r₃
      let w := max z (bump j.b n p)
      change (if killed n t j.b w then some (ks,rs)
              else some ({j with b := w}::ks,rs)) = some (js',ps') at r₄
      obtain ⟨l,hmem,hl⟩ := live
      rcases List.mem_cons.mp hmem with eq | h
      · subst l
        have hw : (w : ℝ) ≤ b (t+1) := by
          unfold w
          rw [Nat.cast_max]
          exact max_le (pass hl) (ls.whole t x j.b _ hs ht hx hD guard₁.1 guard₁.2 hl.2.2.1 adv)
        rw [survives data hs ht hl.2.2.1 hw] at r₄
        simp only [Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at r₄
        rw [← r₄.1]
        exact ⟨_,List.mem_cons_self,hl.1,hl.2.1,hw,hl.2.2.2⟩
      obtain ⟨i,hi,g⟩ := ih tail ⟨l,h,hl⟩
      split at r₄ <;> simp only [Option.some.injEq,Prod.mk.injEq] at r₄ <;> rw [← r₄.1]
      · exact ⟨i,hi,g⟩
      exact ⟨i,List.mem_cons_of_mem _ hi,g⟩

private theorem live_run (data : Trajectory n d b) (ls : Advances n d b)
    (fuel : ℕ) {js : List Bin} {ps : List Nat}
    (hs : n/4 ≤ t) (hx : (x : ℝ) ≤ d t) (live : ∃ j ∈ js, Live n t b j)
    (ok : run n (initial n) fuel t x js ps = true) : False := by
  induction fuel generalizing t x js ps with
  | zero => simp [run] at ok
  | succ fuel ih =>
    rw [run.eq_def] at ok
    dsimp only at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ht,hD⟩,g⟩ := ok
    rw [← threshold.eq_def,ls.limit t x hs ht hx hD] at g
    simp only [Bool.false_eq_true,ite_false] at g
    cases ps with
    | nil => contradiction
    | cons p qs =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at g
      obtain ⟨⟨⟨hok,hxT⟩,adv⟩,step⟩ := g
      have hy := ls.deletion t x (bump x (n-1) p) hs ht hx hD hok hxT adv
      cases he : stepBins n t x (bump x (n-1) p) (initial n) js qs with
      | none => rw [he] at step; contradiction
      | some pair =>
        obtain ⟨ks,rs⟩ := pair
        have g' := live_step data ls hs ht hx hy hD he live
        rw [he] at step
        cases ks with
        | nil => simp at g'
        | cons j js => exact ih (by omega : n/4 ≤ t+1) hy g' step

private theorem initial_pos (hn : 16 ≤ n) (hn' : n < 200) : 0 < (initial n).l := by
  have h : 0 < f2 (n-1) := Nat.mul_pos (by omega) (by omega)
  refine (Nat.le_div_iff_mul_le h).mpr ?_
  change 1 * f2 (n-1) ≤ _
  rw [one_mul]
  have upper : f2 (n-1) ≤ 200*200 := Nat.mul_le_mul (by omega) (by omega)
  have lower : 1 ≤ f2 (n/4) := Nat.mul_pos (by omega) (by omega)
  exact upper.trans (le_trans (by decide : 200*200 ≤ 1*S) (Nat.mul_le_mul_right S lower))

theorem machine_contradiction (hn : 16 ≤ n) (hn' : n < 200)
    (data : Trajectory n d b) (localBounds : Advances n d b) : False := by
  obtain ⟨ps,h⟩ := finite_range n hn hn'
  unfold check at h
  dsimp only at h
  rw [← initial.eq_def] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,ha⟩,g⟩ := h
  apply live_run data localBounds n le_rfl data.start _ g
  have hlo := data.start.trans (data.avg _ le_rfl (by omega))
  have hpos := initial_pos hn hn'
  let A := (frac 73 1000).h
  let B := (frac 80 1000).h
  let C := (frac 86 1000).h
  have ord : 0 < A ∧ A < B ∧ B < C ∧ C < S := by decide
  change (initial n).h < A at ha
  split
  · exact ⟨_, List.mem_cons_self,hlo,data.top,hlo,hpos,by dsimp only; omega⟩
  rcases le_total (b (n/4)) (A : ℝ) with g | g
  · exact ⟨_,List.mem_cons_self,hlo,g,hlo,hpos,ha⟩
  rcases le_total (b (n/4)) (B : ℝ) with f | f
  · exact ⟨⟨A,B,A⟩,by simp [A,B],g,f,g,by dsimp only; omega,by dsimp only; omega⟩
  rcases le_total (b (n/4)) (C : ℝ) with e | e
  · exact ⟨⟨B,C,B⟩,by simp [B,C],f,e,f,by dsimp only; omega,by dsimp only; omega⟩
  exact ⟨⟨C,S,C⟩,by simp [C],e,data.top,e,by dsimp only; omega,by dsimp only; omega⟩

end FranklWang.Replay
