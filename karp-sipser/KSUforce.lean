module
public import KSUrectStats
@[expose] public section
noncomputable section
namespace URect
open Finset KS KSWarning KSLocal KSRandom KSScalar KSAttachment U ULocal Filter Topology

variable {V : Type} [Fintype V] [LinearOrder V] {E : V → V → Prop}
    {δ b ε : ℝ} {n K M L R m : ℕ}

private theorem reach_size (P : Finset V) (K r : ℕ)
    (dirty_bound : ((dirty E K r).card:ℝ) ≤ δ*n)
    (size : (P.card:ℝ)*volume K r ≤ δ*n) :
    ((dirty E K r ∪ spoiled E K r P).card:ℝ) ≤ 2*δ*n := by
  have a := (card_union_le (dirty E K r) (spoiled E K r P)).trans
    (Nat.add_le_add_left (spoiled_le E K r P) _)
  have h := (Nat.cast_le (α:=ℝ)).mpr a
  rw [Nat.cast_add,Nat.cast_mul] at h
  linarith

private theorem force_stable (sym : rev E = E) (P I : Finset V) (a : Clock E P)
    (db : ((dirty E K (2*m+1+1+1)).card:ℝ) ≤ δ/8*n)
    (dm : ((dirty E M (2*R)).card:ℝ) ≤ δ/8*n)
    (ps : (P.card:ℝ)*volume K (2*m+1+1+1) ≤ δ/8*n)
    (is : (I.card:ℝ)*volume M (2*R) ≤ δ/8*n)
    (root_size : (b-δ/4)*n ≤ (active (root (2*m+1+1)) E).card)
    (touch : ∀ v, m+1 < a.rank v → ∃ i ∈ I, near E (2*R) v i) :
    ∃ T : Finset V, (b - δ)*n ≤ T.card ∧ Disjoint T P ∧ Stable (outside E P P) (· ∈ T) := by
  classical
  let X := dirty E K (2*m+1+1+1) ∪ spoiled E K (2*m+1+1+1) P
  let Y := dirty E M (2*R) ∪ spoiled E M (2*R) I
  let T := univ.filter fun x => a.rank x = 0 ∧ x ∉ P
  have mem (x) : x ∈ T ↔ a.rank x = 0 ∧ x ∉ P := by simp [T]
  refine ⟨T,?_,disjoint_left.mpr (fun x h => ((mem x).mp h).2),?_⟩
  · have lo : (active (root (2*m+1+1)) E).card ≤ T.card + (X ∪ Y).card := by
      apply lost
      intro x hx good
      obtain ⟨dx,px⟩ := not_or.mp (mt mem_union.mpr (mt (mem_union_left Y) good))
      obtain ⟨dy,py⟩ := not_or.mp (mt mem_union.mpr (mt (mem_union_right X) good))
      have cl : clean K (2*m+1+1+1) E x := Classical.byContradiction fun bad => dx (mem_dirty.mpr bad)
      have g := untouched sym cl px
      have h := (root_arrival (sym_cut sym P)).mp
        ((g.2 (2*m+1) (by omega)).mp (mem_active.mp hx))
      refine (mem x).mpr ⟨?_,g.1⟩
      by_contra z
      have high : m+1 < a.rank x := lt_of_not_ge (fun le =>
        h ((a.iff_msg x _).mp ⟨Nat.pos_of_ne_zero z,le⟩))
      obtain ⟨i,hi,t⟩ := touch x high
      have y : clean M (2*R) E x := Classical.byContradiction fun bad => dy (mem_dirty.mpr bad)
      exact avoid_spoiled py i (near_cap (clean_bounded y) t) hi
    have a₁ := (Nat.cast_le (α:=ℝ)).mpr (lo.trans (Nat.add_le_add_left (card_union_le X Y) _))
    simp only [Nat.cast_add] at a₁
    have g : (X.card:ℝ) ≤ 2*(δ/8)*n := reach_size _ _ _ db ps
    have h : (Y.card:ℝ) ≤ 2*(δ/8)*n := reach_size _ _ _ dm is
    linarith
  · intro u v e hv
    obtain ⟨w,ne,ew,r⟩ := a.stable u v e ((mem _).mp hv).1
    exact ⟨w,ne,ew,(mem w).mpr ⟨r,ew.2.2⟩⟩

omit [LinearOrder V] in
private theorem force_degree (lp : 0 < L)
    (h : ((dirty E K 1).card:ℝ) ≤ ε/8/L*n)
    (g : 1+((K:ℝ)+1)*L ≤ ε/8*n) (x : V) :
    1+(neigh E x).card*L ≤ ⌊ε/4*n⌋₊ := by
  have l : 0 < (L:ℝ) := by exact_mod_cast lp
  apply Nat.le_floor
  push_cast
  have pos : 0 ≤ ((K:ℝ)+1)*L := by positivity
  by_cases b : (neigh E x).card ≤ K+1
  · have c : ((neigh E x).card:ℝ) ≤ K+1 := by exact_mod_cast b
    linarith [mul_le_mul_of_nonneg_right c l.le]
  have sub : neigh E x ⊆ dirty E K 1 := by
    intro y hy
    apply mem_dirty.mpr
    intro cl
    exact b (clean_bounded cl x (near_symm ⟨y,.inr (mem_neigh.mp hy),rfl⟩))
  have a := mul_le_mul_of_nonneg_right (((Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)).trans h) l.le
  rw [mul_right_comm _ (n:ℝ),div_mul_cancel₀ _ l.ne'] at a
  linarith

omit [Fintype V] [LinearOrder V] in
private theorem small_volume (P : Finset V) (K r : ℕ)
    (h : (P.card:ℝ) ≤ (δ/8/volume K r)*n) :
    (P.card:ℝ)*volume K r ≤ δ/8*n := by
  rw [div_mul_eq_mul_div] at h
  exact (le_div_iff₀ (by unfold volume; positivity)).mp h

theorem force {c δ z ε : ℝ} (hc : 0 < c) (hd : 0 < δ) (hz : 0 < z) (he : 0 < ε)
    (t R : ℕ) (hr : 0 < R) :
    ∃ κ > (0:ℝ), ∀ L : ℕ, R ≤ L → ∃ ξ > (0:ℝ), Usually c z (fun n s =>
      ∀ P : Finset (Fin n), (P.card:ℝ) ≤ ξ*n →
      (¬ ∃ T : Finset (Fin n), (beta c - δ)*n ≤ T.card ∧
        Disjoint T P ∧ Stable (outside (U.net s) P P) (· ∈ T)) →
      ∃ I : Finset (Fin n), Packet (clock (U.net s) P) t R L I ∧
        κ*n ≤ (span (clock (U.net s) P) I).card ∧
        ((span (clock (U.net s) P) I).card:ℝ) ≤ ε*n)
    := by
  have hz' : 0 < z/4 := by positivity
  have hd' : 0 < δ/8 := by positivity
  obtain ⟨M,dm⟩ := (clean_law hc.le hz' hd' (2*R)).exists
  refine ⟨min (ε/8) (δ/8/volume M (2*R)),by unfold volume; positivity,?_⟩
  intro L l
  have lp := hr.trans_le l
  obtain ⟨m,⟨_,r⟩,ml⟩ := ((rate_choice hc hd').and (eventually_ge_atTop (t+L))).exists
  obtain ⟨K,db⟩ := (clean_law hc.le hz' hd' (2*m+1+1+1)).exists
  obtain ⟨D,dd⟩ := (clean_law hc.le hz' (show 0 < ε/8/L by positivity) 1).exists
  have law := Usually.and hc.le (Usually.and hc.le dm db)
    (Usually.and hc.le dd (root_law hc.le hz' hd' (2*m+1+1)))
  rw [show z/4+z/4+(z/4+z/4) = z by ring] at law
  refine ⟨δ/8/volume K (2*m+1+1+1),by unfold volume; positivity,?_⟩
  have big : ∀ᶠ n : ℕ in atTop, (1+((D:ℝ)+1)*L)/(ε/8) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  unfold Usually at *
  filter_upwards [law,big,valid hc.le] with n hn sz ok
  apply le_trans _ hn
  apply mass_mono ok.2.1 ok.2.2.le
  intro s
  apply mt
  rintro ⟨⟨dm',db'⟩,dd',rl⟩ P ps no
  have bound := (div_le_iff₀ (by positivity)).mp sz
  rw [mul_comm (n:ℝ)] at bound
  let B := ⌊ε/4*n⌋₊
  have q : ((D:ℝ)+1)*L ≥ L := by nlinarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) D]
  have bl : ε/8*n ≤ B := by
    have u : ε/4*n < (B:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  have lb : L ≤ B := by exact_mod_cast (show (L:ℝ) ≤ B by linarith)
  let a := clock (U.net s) P
  obtain ⟨I,hI,ub,ab⟩ := packet a t hr l lb (force_degree lp dd' bound)
  refine ⟨I,hI,?_,?_⟩
  · have sub : I.card ≤ (span a I).card := card_le_card subset_union_left
    apply le_trans _ ((Nat.cast_le (α:=ℝ)).mpr sub)
    rcases ab with large|touch
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ok.1.le).trans
        (bl.trans ((Nat.cast_le (α:=ℝ)).mpr large))
    by_contra! small
    apply no
    have root_size : (beta c - δ/4)*n ≤ (active (root (2*m+1+1)) (U.net s)).card := by
      linarith [(abs_le.mp rl).1,mul_le_mul_of_nonneg_right (abs_le.mp r).1 ok.1.le]
    refine force_stable (show rev (U.net s) = U.net s by funext x y; exact propext ⟨U.sym s _ _,U.sym s _ _⟩) P I a db' dm' (small_volume _ _ _ ps)
      (small_volume _ _ _ (small.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ok.1.le)))
      root_size (fun v hv => touch v (by omega))
  · have span_le : (span a I).card ≤ 4*B := by
      have g := (card_union_le I (I.image a.activator)).trans (Nat.add_le_add_left card_image_le _)
      unfold span; omega
    have bu : (B:ℝ) ≤ ε/4*n := Nat.floor_le (by positivity)
    have p := (Nat.cast_le (α:=ℝ)).mpr span_le
    push_cast at p
    change ((span a I).card:ℝ) ≤ _
    linarith

end URect
end
