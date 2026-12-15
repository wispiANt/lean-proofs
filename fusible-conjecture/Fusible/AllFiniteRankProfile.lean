module

public import Fusible.RankExceptionBudget
public import Fusible.RankFiveReference

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos Digits Ordered Point value Word)
noncomputable section

/-- The exceptional values at fixed rank are the forward closure of a
single one-bit seed below two. -/
inductive RankExceptionReach (i : ℕ) : ℚ → Prop where
  | seed : RankExceptionReach i (2-bit (i-1))
  | image {r q : ℚ} : RankExceptionReach i r → StrictRankEdge r q → RankExceptionReach i q

theorem RankExceptionReach.grid_bound {i : ℕ} {x : ℚ} (h : RankExceptionReach i x) (i2 : 2≤i) :
    EnxLimit.Grid x (rankExceptionGridBound i) := by
  have chain : x=2-bit (i-1) ∨ ∃ (q : ℚ) (e : StrictRankEdge (2-bit (i-1)) q) (n : ℕ),
      StrictRankTail e n x := by
    induction h with
    | seed => exact Or.inl rfl
    | @image r q history next rec =>
      rcases rec with seed|⟨t,e,n,path⟩
      · subst r
        exact Or.inr ⟨q,next,0,.stop next⟩
      · exact Or.inr ⟨t,e,n+1,path.snoc next⟩
  rcases chain with eq|⟨q,e,n,path⟩
  · rw [eq]
    have gg : EnxLimit.Grid (2:ℚ) (i-1) := by simpa only [one_add_one_eq_two] using gAdd (gOne (i-1)) (gOne (i-1))
    exact gUp (gSub gg (gPow _ _ le_rfl)) (by unfold rankExceptionGridBound; omega)
  · exact path.exception_seed_grid_bound i2

private theorem finite_rank_seed_below_two {x : ℚ} {i d : ℕ}
    (fx : IsFusible x) (lo : 15/8≤x) (hi : x<2) (g : EnxLimit.Grid x (d+1))
    (ng : ¬EnxLimit.Grid x d) (rank : HasLeftRank i x) (no : ¬HasLeftRank (i+1) x) :
    hmax x=d+1+i ∨ (hmax x=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i x) := by
  have gg : EnxLimit.Grid (2:ℚ) (d+1) := by simpa only [one_add_one_eq_two] using gAdd (gOne (d+1)) (gOne (d+1))
  obtain ⟨w,ord,eq,bits⟩ := Theorem6.digits_of_grid (d+1) 0 (2-x) (by simpa using gSub gg g)
    (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => rw [Theorem6.value_nil] at eq; linarith
  | cons a r =>
    have wd : Digits (a::r) := ⟨ord,fun j jj => (bits j jj).1⟩
    have e : Point 1 (a::r)=x := by
      change (1:ℚ)+1-value (a::r)=x
      linarith
    have rank_data := exact_digit_rank wd (e.symm ▸ fx) (e.symm ▸ rank) (e.symm ▸ no)
    have hEnd : Theorem6.endBit (a::r)=d+1 := by
      apply le_antisymm
      · simpa only [Nat.zero_add] using (bits _ (Theorem6.endBit_mem (by simp))).2
      · by_contra! small
        have gv : EnxLimit.Grid (value (a::r)) d :=
          Theorem6.value_grid (fun j hj => (Theorem6.endBit_bound ord j hj).trans (by omega))
        have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
        exact ng (by convert gSub g2 gv using 1; linarith)
    have hh := (Theorem6.level_one_height wd).2.2 (e.symm ▸ fx)
    rw [e,hEnd] at hh
    cases r with
    | nil =>
      have ad : a=d+1 := by simpa [Theorem6.endBit] using hEnd
      have ap := wd.2 a (by simp)
      have ii : i=a+1 := by simp only [List.length_cons,List.length_nil] at rank_data; omega
      have root : x=2-bit (i-1) := by
        rw [show i-1=a by omega,←e]
        norm_num [Point]
      simp only [List.length_cons,List.length_nil,if_pos] at hh
      exact Or.inr ⟨by omega,by omega,root.symm ▸ RankExceptionReach.seed⟩
    | cons b r =>
      simp only [List.length_cons] at rank_data hh
      rw [if_neg (by omega)] at hh
      exact Or.inl (by omega)

/-- Under smaller Good, every earlier point of exact finite left rank has
ordinary height or one extra level transported from the rank's seed. -/
theorem earlier_finite_rank_height_or_exception {P : ℚ} (ih : IH P) {i : ℕ} :
    ∀ x, IsFusible x → 15/8≤x → x<P → ∀ d, EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d →
      HasLeftRank i x → ¬HasLeftRank (i+1) x →
      hmax x=d+1+i ∨ (hmax x=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i x) := by
  suffices key : ∀ s : {x : ℚ // IsFusible x}, 15/8≤s.val → s.val<P → ∀ d,
      EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d → HasLeftRank i s.val →
      ¬HasLeftRank (i+1) s.val →
      hmax s.val=d+1+i ∨ (hmax s.val=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i s.val) by
    exact fun x fx => key ⟨x,fx⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro slo sp d g ng rank no
    by_cases sx : s.val<2
    · exact finite_rank_seed_below_two s.property slo sx g ng rank no
    have x2 := le_of_not_gt sx
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 (finite_rank_not_bottom x2 no)
    let v := base s.val
    let n := idx s.val
    let r := ref s.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have gd := ih s.val s.property sp _ _ _ iv
    change IsFusible r ∧ hmax s.val=hmax r+1 at gd
    have link := gd.2
    have rr : HasLeftRank i r := rank_push_reference fv ih i lo hi sp.le rank
    have nr : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
    have lt : r<s.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    have least : LeastGrid s.val (d+1) := ⟨g,fun j hj gj => ng (gUp gj (by omega))⟩
    have gr : LeastGrid r d := by
      have t := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) least).2
      simpa only [T_eq iv,Nat.add_sub_cancel] using t
    obtain ⟨dp,rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
    have gr' : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
    have nr' : ¬EnxLimit.Grid r (d-1) := gr.2 _ (by omega)
    rcases rec ⟨r,gd.1⟩ lt rlo (lt.trans sp) (d-1) gr' nr' rr nr with h|⟨h,i2,reach⟩
    · exact Or.inl (by rw [link,h]; omega)
    · exact Or.inr ⟨by rw [link,h]; omega,i2,.image reach ⟨v,n,fv,v1,lo,hi,rfl⟩⟩

/-- Beyond the explicit exception cutoff, earlier exact finite-rank heights
obey the uncorrected formula. This supplies the arbitrary-surplus cell law. -/
theorem earlier_finite_cell_rank_profile {P : ℚ} (ih : IH P) (p : ℕ) :
    CellRankHeightProfileThrough P (rankExceptionGridBound p) p := by
  intro x k i x2 xp large ip g ng r nr
  have kp : 0<k := by omega
  have eq : k-1+1=k := Nat.sub_add_cancel kp
  have g' : EnxLimit.Grid x (k-1+1) := eq.symm ▸ g
  rcases earlier_finite_rank_height_or_exception ih x r.fusible (by linarith) xp (k-1) g' ng r nr with h|⟨_,i2,reach⟩
  · rwa [eq] at h
  · have coarse := reach.grid_bound i2
    have cap := rankExceptionGridBound_mono ip
    exact (ng (gUp coarse (by omega))).elim

/-- A coarse grid beyond the exception cutoff absorbs every earlier extra
height level, even when the point's own denominator is substantially smaller. -/
theorem earlier_finite_rank_height_cap {P x : ℚ} {p i k : ℕ} (ih : IH P)
    (x2 : 2≤x) (xp : x<P) (fx : IsFusible x) (ip : i≤p)
    (fine : rankExceptionGridBound p<k) (g : EnxLimit.Grid x k) (no : ¬HasLeftRank (i+1) x) :
    hmax x≤k+i := by
  classical
  have jr : ∃ a, ¬ HasLeftRank (a+1) x := ⟨i,no⟩
  let j := Nat.find jr
  have ji : j≤i := Nat.find_min' jr no
  have nj : ¬ HasLeftRank (j+1) x := Nat.find_spec jr
  have rj : HasLeftRank j x := by
    by_cases j0 : j=0
    · rw [j0]
      exact fx
    · have least := Nat.find_min jr (show j-1<j by omega)
      simpa only [Nat.sub_add_cancel (show 1≤j by omega),not_not] using least
  have ex : ∃ d, EnxLimit.Grid x d := ⟨k,g⟩
  let e := Nat.find ex
  have ek : e≤k := Nat.find_min' ex g
  have ge : EnxLimit.Grid x e := Nat.find_spec ex
  have least : LeastGrid x e := ⟨ge,fun _ lt => Nat.find_min ex lt⟩
  have ep := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) least).1
  have e1 : e-1+1=e := Nat.sub_add_cancel ep
  have found := earlier_finite_rank_height_or_exception ih x fx (by linarith) xp
    (e-1) (e1.symm ▸ ge) (least.2 _ (by omega)) rj nj
  rw [e1] at found
  rcases found with h|⟨h,j2,reach⟩
  · omega
  · have b := reach.grid_bound j2
    have cap := rankExceptionGridBound_mono (ji.trans ip)
    have small : e≤rankExceptionGridBound j := Nat.find_min' ex b
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_finite_rank_height_or_exception
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_finite_cell_rank_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_finite_rank_height_cap
