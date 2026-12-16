module

public import OrdinaryDiversity.PolyRealShadow

@[expose] public section

namespace FranklWang.Barrier
noncomputable section

def eN (n : Nat) : ℝ := 1/n
def pN (n t : Nat) := (t : ℝ)*eN n

theorem pN_succ (n t : Nat) : pN n (t+1) = pN n t + eN n := by
  simp [pN,add_mul]

theorem pN_start {n : Nat} (hn : 200 ≤ n) : pN n (n/4) = sR (n%4) (eN n) := by
  have h : (n : ℝ) = ((n%4 : Nat) : ℝ) + 4*((n/4 : Nat) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n 4).symm
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold pN sR eN
  field_simp
  linarith

theorem pN_end {n : Nat} (hn : 200 ≤ n) :
    pN n (n/2) = 1/2 ∨ pN n (n/2) = 1/2-eN n/2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold pN eN
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · have : (n : ℝ) = 2*((n/2 : Nat) : ℝ) := by exact_mod_cast h
    left; field_simp; linarith
  have : (n : ℝ) = 2*((n/2 : Nat) : ℝ)+1 := by exact_mod_cast h
  right; field_simp; linarith

theorem cut_bounds {i : Nat} (hi : i < 6) :
    425/1000 ≤ cutR i ∧ cutR i ≤ 450/1000 := by
  have h : (i : ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
  unfold cutR cut S
  rw [ite_eq_right (show i ≠ 6 by omega)]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem choose_bin (a : ℝ) (f : Nat → ℝ) (h : f 0 ≤ a) (k : Nat) :
    ∃ i ≤ k, f i ≤ a ∧ (i < k → a ≤ f (i+1)) := by
  induction k with
  | zero => exact ⟨0,le_rfl,h,by omega⟩
  | succ k ih =>
    rcases le_total (f (k+1)) a with e|e
    · exact ⟨_,le_rfl,e,by omega⟩
    obtain ⟨i,hi,hx,hy⟩ := ih
    refine ⟨i,by omega,hx,fun _ => ?_⟩
    rcases lt_or_eq_of_le hi with g|rfl
    · exact hy g
    exact e

def Rate (i r : Nat) (p e : ℝ) :=
  let s := sR r e
  let Gp := GR s e (edgeR i r e) (muR s e)
  (p*Gp p+(1-p-e)*Gp (p+e))/((1-e)*(1-LR r e/edgeR (i+1) r e))

/-- Local implications only. All bin choices, rank transitions, telescoping
and endpoint contradictions are handled in continuum. -/
structure Steps (n : Nat) (D B : Nat → ℝ) : Prop where
  del : ∀ t, n/4 ≤ t → t < n/2 →
    F d (pN n t) (eN n) ≤ D t → ShadowTest 7 (pN n t) (eN n) →
    F d (pN n (t+1)) (eN n) ≤ D (t+1)
  all : ∀ t i, n/4 ≤ t → t < n/2 → i ≤ 6 →
    F d (pN n t) (eN n) ≤ D t → ShadowTest 7 (pN n t) (eN n) →
    F (row i) (pN n t) (eN n) ≤ B t → ShadowTest i (pN n t) (eN n) →
    F (row i) (pN n (t+1)) (eN n) ≤ B (t+1)
  grow : ∀ t i, n/4 ≤ t → t < n/2 → i < 6 → cutR i ≤ pN n t →
    edgeR i (n%4) (eN n) ≤ B (n/4) → B (n/4) ≤ edgeR (i+1) (n%4) (eN n) →
    LR (n%4) (eN n) < edgeR (i+1) (n%4) (eN n) →
    GrowthTest i (n%4) (pN n t) (eN n) →
    eN n*Rate i (n%4) (pN n t) (eN n) ≤ B (t+1)-B t

theorem continuum {n : Nat} {D B : Nat → ℝ} (hn : 200 ≤ n) (steps : Steps n D B)
    (hd : LR (n%4) (eN n) ≤ D (n/4)) (hb : D (n/4) ≤ B (n/4))
    (hend : B (n/2) ≤ pN n (n/2)) : False := by
  have hr : n%4 < 4 := by omega
  have he : 0 < eN n := by
    unfold eN; have : 0 < n := by omega
    positivity
  have hh : eN n ≤ 1/200 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have start := start_real hr he.le hh
  have fin := pN_end hn
  have top : pN n (n/2) ≤ 1/2 := by rcases fin with g|g <;> linarith
  have init : 197/800 ≤ pN n (n/4) ∧ pN n (n/4) ≤ 1/4 := by
    rw [pN_start hn]
    unfold sR
    have hr' : ((n%4 : Nat) : ℝ) ≤ 3 := by exact_mod_cast (show n%4 ≤ 3 by omega)
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (n%4)]
  have mono : Monotone (pN n) := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) he.le
  obtain ⟨i,hi,lo,up⟩ := choose_bin (B (n/4)) (fun i => edgeR i (n%4) (eN n))
    (start.1.le.trans (hd.trans hb)) 6
  have test (t : Nat) (hs : n/4 ≤ t) (ht : t ≤ n/2) :
      ShadowTest 7 (pN n t) (eN n) :=
    shadow_real (by decide) (init.1.trans (mono hs)) ((mono ht).trans top) he.le hh
  have del (t : Nat) (hs : n/4 ≤ t) (ht : t ≤ n/2) : F d (pN n t) (eN n) ≤ D t := by
    induction t, hs using Nat.le_induction with
    | base => rw [pN_start hn]; exact start.2.1.le.trans hd
    | succ t hs ih => exact steps.del t hs ht (ih (by omega)) (test t hs (by omega))
  have whole (t : Nat) (hs : n/4 ≤ t) (ht : t ≤ n/2)
      (before : ∀ j, n/4 ≤ j → j < t → pN n j ≤ cutR i) :
      F (row i) (pN n t) (eN n) ≤ B t := by
    induction t, hs using Nat.le_induction with
    | base =>
      rw [pN_start hn]
      by_cases g : i = 0
      · subst i; exact start.2.2.1.le.trans (hd.trans hb)
      exact (start.2.2.2 i (by omega) hi).2.2.le.trans lo
    | succ t hs ih =>
      apply steps.all t i hs ht hi (del t hs (by omega)) (test t hs (by omega))
        (ih (by omega) (fun j hj hj' => before j hj (by omega)))
      exact shadow_real (by omega) (init.1.trans (mono hs))
        (by rw [shadowEnd,ite_eq_right (by omega : i ≠ 7)]; exact before t hs (by omega)) he.le hh
  by_cases last : i = 6
  · subst i
    have eq : cutR 6 = 1/2 := by unfold cutR cut S; norm_num
    have h := whole (n/2) (by omega) le_rfl (fun j _ gj =>
      (mono gj.le).trans (top.trans_eq eq.symm))
    have z := finish_real (i:=6) (t:=0) le_rfl le_rfl zero_le_one he.le hh fin
    exact (not_lt_of_ge (h.trans hend)) z
  have rich : i < 6 := by omega
  obtain ⟨low,high⟩ := cut_bounds rich
  have existsCut : ∃ j, cutR i ≤ pN n j := by
    refine ⟨n/2,?_⟩
    rcases fin with g|g <;> linarith
  let k := Nat.find existsCut
  have hk : cutR i ≤ pN n k := Nat.find_spec existsCut
  have hk' : k ≤ n/2 := Nat.find_min' existsCut (by rcases fin with g|g <;> linarith)
  have hs : n/4 < k := by
    by_contra! g
    linarith [mono g]
  have before (j : Nat) (_ : n/4 ≤ j) (hj : j < k) : pN n j ≤ cutR i :=
    le_of_not_ge (Nat.find_min existsCut hj)
  have hstep : pN n k ≤ cutR i + eN n := by
    have h := before (k-1) (by omega) (by omega)
    have g := pN_succ n (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at g
    linarith
  have telescope (t : Nat) (gt : k ≤ t) (lt : t ≤ n/2) :
      F (row i) (pN n k) (eN n) + Q i (pN n t) - Q i (pN n k) ≤ B t := by
    induction t, gt using Nat.le_induction with
    | base => rw [add_sub_cancel_right]; exact whole k hs.le hk' before
    | succ t gt ih =>
      have h := hk.trans (mono gt)
      have g := growth_real rich hr h ((mono (by omega : t ≤ n/2)).trans top) he.le hh
      have step := steps.grow t i (by omega) lt rich h lo (up rich)
        (start.2.2.2 (i+1) (by omega) rich).1 g
      have diff : Qs i (pN n t) (eN n) < Rate i (n%4) (pN n t) (eN n) := g.2.2
      rw [pN_succ]
      linarith only [step,ih (by omega),Q_step i (pN n t) (eN n),mul_lt_mul_of_pos_left diff he]
  let θ := (pN n k-cutR i)/eN n
  have hp : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk) he.le
  have hq : θ ≤ 1 := (div_le_one he).mpr (by linarith)
  have eq : cutR i + θ*eN n = pN n k := by
    unfold θ; rw [div_mul_cancel₀ _ he.ne']; ring
  have z := finish_real hi hp hq he.le hh fin
  dsimp only at z
  rw [ite_eq_right last,eq] at z
  exact (not_lt_of_ge ((telescope _ hk' le_rfl).trans hend)) z

end
end FranklWang.Barrier
