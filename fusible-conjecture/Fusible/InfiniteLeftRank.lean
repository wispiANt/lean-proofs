module

public import Fusible.RankCoarseBudget
public import Fusible.RunBottomCoverage

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section
set_option maxHeartbeats 800000

/-- All finite left derivatives contain this point. -/
def InfiniteLeftRank (x : ℚ) : Prop := ∀ n, HasLeftRank n x

/-- The points with every finite left rank accumulate from below. -/
def InfiniteLeftAccumulation (x : ℚ) : Prop :=
  IsFusible x ∧ ∀ t<x, ∃ y, t<y ∧ y<x ∧ InfiniteLeftRank y

private theorem no_translate_near {q : ℚ} (missing : ¬IsFusible (q-1)) :
    ∃ t, t<q ∧ ∀ x, t<x → x<q → ¬IsFusible (x-1) := by
  by_contra! bad
  have lim : LeftLim ((q-1:ℚ):ℝ) := by
    intro ε hε
    obtain ⟨δ,hd,hδε⟩ := exists_rat_btwn hε
    have dpos : (0:ℚ)<δ := by exact_mod_cast hd
    obtain ⟨x,lo,hi,hx⟩ := bad (q-δ) (by linarith)
    have xl : ((q-δ:ℚ):ℝ) < (x:ℝ) := by exact_mod_cast lo
    have xh : (x:ℝ) < (q:ℝ) := by exact_mod_cast hi
    exact ⟨x-1,hx,by push_cast at *; linarith,by push_cast; linarith⟩
  obtain ⟨y,fy,e⟩ := closed lim
  exact missing ((Rat.cast_injective e) ▸ fy)

private theorem rank_mono_sup {n : ℕ} {a : ℕ → ℚ} {A : ℝ}
    (hA : A = ⨆ m, (a m : ℝ)) (hbd : BddAbove (Set.range fun m => (a m : ℝ)))
    (hm : ∀ i j, i≤j → (a i:ℝ)≤a j) (hr : ∀ m, HasLeftRank n (a m)) :
    ∃ x : ℚ, (x:ℝ)=A ∧ HasLeftRank n x ∧
      ((∃ N, ∀ m, N≤m → (a m:ℝ)=A) ∨ HasLeftRank (n+1) x) := by
  by_cases hit : ∃ N, (a N:ℝ)=A
  · obtain ⟨N,e⟩ := hit
    refine ⟨a N,e,hr N,Or.inl ⟨N,?_⟩⟩
    intro m nm
    exact le_antisymm (hA.symm ▸ le_ciSup hbd m) (e ▸ hm N m nm)
  have between : ∀ t<A, ∃ m, t<(a m:ℝ) ∧ (a m:ℝ)<A := by
    intro t ht
    obtain ⟨m,h⟩ := exists_lt_of_lt_ciSup (hA ▸ ht)
    exact ⟨m,h,lt_of_le_of_ne (hA.symm ▸ le_ciSup hbd m) (fun e => hit ⟨m,e⟩)⟩
  have left : LeftLim A := by
    intro ε hε
    obtain ⟨m,lo,hi⟩ := between (A-ε) (by linarith)
    exact ⟨a m,(hr m).fusible,lo,hi⟩
  obtain ⟨x,fx,ex⟩ := closed left
  have strong : HasLeftRank (n+1) x := by
    refine ⟨fx,?_⟩
    intro t tx
    have tA : (t:ℝ)<A := ex ▸ (by exact_mod_cast tx)
    obtain ⟨m,lo,hi⟩ := between t tA
    rw [←ex] at hi
    exact ⟨a m,by exact_mod_cast lo,by exact_mod_cast hi,hr m⟩
  exact ⟨x,ex,strong.pred,Or.inr strong⟩

private theorem split_rank_of_cofinal_pairs {q : ℚ} {i j : ℕ}
    (missing : ¬IsFusible (q-1))
    (near : ∀ t<q, ∃ a b : ℚ, HasLeftRank i a ∧ HasLeftRank j b ∧ |a-b|<1 ∧
      t<(a+b+1)/2 ∧ (a+b+1)/2<q) :
    ∃ a b : ℚ, Split q a b ∧
      ((HasLeftRank (i+1) a ∧ HasLeftRank j b) ∨ (HasLeftRank i a ∧ HasLeftRank (j+1) b)) := by
  have pairs (n : ℕ) := near (q-1/((n:ℚ)+1)) (sub_lt_self _ (by positivity))
  choose a b ra rb leg lo hi using pairs
  obtain ⟨g,hg⟩ := (isWF_fusible.isPWO.prod isWF_fusible.isPWO).exists_monotone_subseq
    (f := fun n => (a n,b n)) (fun n => ⟨(ra n).fusible,(rb n).fusible⟩)
  let u (n : ℕ) : ℝ := (a (g n):ℝ)
  let v (n : ℕ) : ℝ := (b (g n):ℝ)
  have hum : Monotone u := by
    intro i j ij
    have h := hg ij
    simp only [Function.comp,Prod.mk_le_mk] at h
    dsimp [u]
    exact_mod_cast h.1
  have hvm : Monotone v := by
    intro i j ij
    have h := hg ij
    simp only [Function.comp,Prod.mk_le_mk] at h
    dsimp [v]
    exact_mod_cast h.2
  have hi' (n : ℕ) : (u n+v n+1)/2 < (q:ℝ) := by
    dsimp [u,v]
    exact_mod_cast hi (g n)
  have leg' (n : ℕ) : u n < v n+1 ∧ v n < u n+1 := by
    obtain ⟨l,r⟩ := abs_lt.mp (leg (g n))
    have l' : (-1:ℝ) < (a (g n):ℝ)-(b (g n):ℝ) := by exact_mod_cast l
    have r' : (a (g n):ℝ)-(b (g n):ℝ) < 1 := by exact_mod_cast r
    dsimp [u,v]
    constructor <;> linarith
  have bu : BddAbove (Set.range u) := ⟨q,by
    rintro _ ⟨m,rfl⟩
    linarith [(leg' m).1,hi' m]⟩
  have bv : BddAbove (Set.range v) := ⟨q,by
    rintro _ ⟨m,rfl⟩
    linarith [(leg' m).2,hi' m]⟩
  set U := ⨆ n, u n with hU
  set V := ⨆ n, v n with hV
  have lu (n : ℕ) : u n≤U := le_ciSup bu n
  have lv (n : ℕ) : v n≤V := le_ciSup bv n
  have eq : U+V+1=2*(q:ℝ) := by
    apply le_antisymm
    · have bound : U≤2*(q:ℝ)-1-V := by
        apply ciSup_le
        intro m
        have bound' : V≤2*(q:ℝ)-1-u m := by
          apply ciSup_le
          intro n
          have h1 := hum (le_max_left m n)
          have h2 := hvm (le_max_right m n)
          linarith [hi' (max m n)]
        linarith
      linarith
    · by_contra! short
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show (0:ℝ)<(q:ℝ)-(U+V+1)/2 by linarith)
      have ge : (n:ℝ)≤g n := by exact_mod_cast g.strictMono.id_le n
      have mul : 1/((g n:ℝ)+1)≤1/((n:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have lo' : (q:ℝ)-1/((g n:ℝ)+1)<(u n+v n+1)/2 := by
        have cast : ((q-1/((g n:ℚ)+1):ℚ):ℝ)<(((a (g n)+b (g n)+1)/2:ℚ):ℝ) :=
          Rat.cast_lt.mpr (lo (g n))
        simpa [u,v,Rat.cast_div,Rat.cast_sub,Rat.cast_add] using cast
      linarith [lu n,lv n]
  obtain ⟨A,eA,rA,altA⟩ := rank_mono_sup hU bu hum (fun m => ra (g m))
  obtain ⟨B,eB,rB,altB⟩ := rank_mono_sup hV bv hvm (fun m => rb (g m))
  have sum : (A+B+1)/2=q := by
    have eq' : ((((A+B+1)/2:ℚ):ℝ))=(q:ℝ) := by push_cast; linarith
    exact Rat.cast_injective eq'
  have uv : U≤V+1 := ciSup_le fun m => by linarith [(leg' m).1,lv m]
  have vu : V≤U+1 := ciSup_le fun m => by linarith [(leg' m).2,lu m]
  have strict : |A-B|<1 := by
    rw [abs_lt]
    constructor
    · have le : B≤A+1 := by exact_mod_cast (show (B:ℝ)≤(A:ℝ)+1 by linarith)
      rcases le.lt_or_eq with h|h
      · linarith
      · exact (missing ((show A=q-1 by linarith) ▸ rA.fusible)).elim
    · have le : A≤B+1 := by exact_mod_cast (show (A:ℝ)≤(B:ℝ)+1 by linarith)
      rcases le.lt_or_eq with h|h
      · linarith
      · exact (missing ((show B=q-1 by linarith) ▸ rB.fusible)).elim
  refine ⟨A,B,⟨rA.fusible,rB.fusible,strict,sum⟩,?_⟩
  rcases altA with ⟨M,hM⟩|hA
  · rcases altB with ⟨N,hN⟩|hB
    · have h1 := hM (max M N) (le_max_left _ _)
      have h2 := hN (max M N) (le_max_right _ _)
      exact (show False by linarith [hi' (max M N)]).elim
    · exact Or.inr ⟨rA,hB⟩
  · exact Or.inl ⟨hA,rB⟩

/-- Away from translates by one, every finite left-rank bound is realized
as a sum of ranks in a strict representation. -/
theorem left_rank_attained_in_split {q : ℚ} {n : ℕ} (pos : 0<q)
    (missing : ¬IsFusible (q-1)) (rank : HasLeftRank n q) :
    ∃ a b : ℚ, ∃ i j : ℕ, Split q a b ∧ i+j=n ∧ HasLeftRank i a ∧ HasLeftRank j b := by
  classical
  induction n generalizing q with
  | zero =>
      cases rank with
      | zero => exact (lt_irrefl 0 pos).elim
      | fuse a b fa fb leg => exact ⟨a,b,0,0,⟨fa,fb,leg,rfl⟩,rfl,fa,fb⟩
  | succ n rec =>
      obtain ⟨t0,ht0,absent⟩ := no_translate_near missing
      let P (i : Fin (n+1)) (t : ℚ) :=
        ∃ a b : ℚ, HasLeftRank i a ∧ HasLeftRank (n-i) b ∧ |a-b|<1 ∧
          t<(a+b+1)/2 ∧ (a+b+1)/2<q
      have someRank (t : ℚ) (tq : t<q) : ∃ i, P i t := by
        obtain ⟨x,lo,hi,rx⟩ := rank.2 (max (max t t0) 0) (max_lt (max_lt tq ht0) pos)
        have xt0 := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt lo)
        obtain ⟨a,b,i,j,split,m,ra,rb⟩ := rec ((le_max_right _ _).trans_lt lo) (absent x xt0 hi) rx
        refine ⟨⟨i,by omega⟩,a,b,ra,?_ ,split.valid,?_ ,?_⟩
        · simpa only [show n-i=j by omega] using rb
        · rw [split.value]
          exact (le_max_left t t0).trans_lt ((le_max_left _ _).trans_lt lo)
        · rwa [split.value]
      have cofinal : ∃ i, ∀ t<q, P i t := by
        by_contra! fail
        choose cut hcut avoid using fail
        let all : Finset (Fin (n+1)) := Finset.univ
        have allNE : all.Nonempty := Finset.univ_nonempty
        let t := all.sup' allNE cut
        have tq : t<q := (Finset.sup'_lt_iff allNE).mpr (fun i _ => hcut i)
        obtain ⟨i,a,b,ra,rb,leg,lo,hi⟩ := someRank t tq
        have ct : cut i≤t := Finset.le_sup' cut (Finset.mem_univ i)
        exact avoid i ⟨a,b,ra,rb,leg,ct.trans_lt lo,hi⟩
      obtain ⟨i,pairs⟩ := cofinal
      obtain ⟨a,b,split,(⟨ra,rb⟩|⟨ra,rb⟩)⟩ := split_rank_of_cofinal_pairs missing pairs
      · exact ⟨a,b,(i:ℕ)+1,n-i,split,by omega,ra,rb⟩
      · exact ⟨a,b,i,n-i+1,split,by omega,ra,rb⟩

theorem split_pairs_finite (q : ℚ) :
    {p : ℚ × ℚ | Split q p.1 p.2}.Finite := by
  have antichain : IsAntichain (·≤·) {p : ℚ × ℚ | Split q p.1 p.2} := by
    intro p hp r hr unequal order
    have pval : (p.1+p.2+1)/2=q := hp.value
    have rval : (r.1+r.2+1)/2=q := hr.value
    have ord : p.1≤r.1 ∧ p.2≤r.2 := order
    exact unequal (Prod.ext (by linarith [ord.1,ord.2]) (by linarith [ord.1,ord.2]))
  exact antichain.finite_of_partiallyWellOrderedOn ((isWF_fusible.isPWO.prod
    isWF_fusible.isPWO).mono (fun _ h => ⟨h.left,h.right⟩))

/-- A non-translate of infinite left rank has a strict split with an
operand of infinite left rank. -/
theorem infinite_left_rank_attained_in_split {q : ℚ} (pos : 0<q)
    (missing : ¬IsFusible (q-1)) (rank : InfiniteLeftRank q) :
    ∃ a b : ℚ, Split q a b ∧ InfiniteLeftRank a := by
  classical
  by_contra! fail
  let Pairs := {p : ℚ × ℚ // Split q p.1 p.2}
  let _ : Fintype Pairs := (split_pairs_finite q).fintype
  have finite (p : Pairs) : ∃ m n, ¬HasLeftRank m p.val.1 ∧ ¬HasLeftRank n p.val.2 := by
    have a := fail p.val.1 p.val.2 p.property
    have b := fail p.val.2 p.val.1 p.property.swap
    obtain ⟨m,hm⟩ := not_forall.mp a
    obtain ⟨n,hn⟩ := not_forall.mp b
    exact ⟨m,n,hm,hn⟩
  choose m n noM noN using finite
  let N := Finset.univ.sup (fun p : Pairs => m p+n p)
  obtain ⟨a,b,i,j,split,eq,ra,rb⟩ := left_rank_attained_in_split pos missing (rank N)
  let p : Pairs := ⟨(a,b),split⟩
  have up : m p+n p≤N := Finset.le_sup (f := fun r => m r + n r) (Finset.mem_univ p)
  have ia : i<m p := lt_of_not_ge (fun h => noM p (rank_weaken h ra))
  have jb : j<n p := lt_of_not_ge (fun h => noN p (rank_weaken h rb))
  omega

/-- Infinite left rank is preserved by strict fusion with an occupied point. -/
theorem InfiniteLeftRank.fuse {q a b : ℚ} (rank : InfiniteLeftRank a) (sp : Split q a b) :
    InfiniteLeftRank q := by
  intro n
  simpa only [Nat.add_zero,sp.value] using (rank n).fuse (j := 0) sp.right sp.valid

/-- A point below two has finite left rank. -/
theorem infinite_left_rank_ge_two {q : ℚ} (rank : InfiniteLeftRank q) : 2≤q := by
  by_contra! small
  rcases lt_trichotomy q 1 with lo|rfl|hi
  · rcases (rank 0).nonneg.eq_or_lt with zero|pos
    · obtain ⟨x,lo,hi,rx⟩ := (rank 1).2 (-1) (by linarith)
      linarith [rx.nonneg]
    · have top : (0:ℚ)+2*gapOf 0=1 := by norm_num [gapOf, hmax_zero]
      have fq : IsFusible q := rank 0
      obtain ⟨j,e,_⟩ := run_char IsFusible.zero fq pos.le (by rwa [←Splits.two_gap,top])
      change q=Splits.sj 0 j at e
      cases j with
      | zero => rw [RunWords.sj_zero] at e; linarith
      | succ n => exact (rank 1).no_succ (e ▸ Theorem6.run_point_succ' IsFusible.zero n)
  · have top : (0:ℚ)+2*gapOf 0=1 := by norm_num [gapOf, hmax_zero]
    exact run_top_not_left_rank_two IsFusible.zero (top.symm ▸ rank 2)
  · obtain ⟨n,no⟩ := finite_left_rank_between_one_two (rank 0) hi small
    exact no (rank n)

/-- Infinite left rank is generated by translates of occupied points at
least one and strict fusions with occupied points. -/
theorem infinite_left_rank_iff_translate_or_split {q : ℚ} : InfiniteLeftRank q ↔
    (2≤q ∧ IsFusible (q-1)) ∨ ∃ a b, Split q a b ∧ InfiniteLeftRank a := by
  constructor
  · intro rank
    have two := infinite_left_rank_ge_two rank
    by_cases f : IsFusible (q-1)
    · exact Or.inl ⟨two,f⟩
    · exact Or.inr (infinite_left_rank_attained_in_split (by linarith) f rank)
  · rintro (⟨two,f⟩|⟨a,b,sp,rank⟩)
    · intro n
      simpa using add_one_every_left_rank f (show 1≤q-1 by linarith) n
    · exact rank.fuse sp

inductive ReachesInfiniteTranslate : ℚ → Prop where
  | translate {q : ℚ} (two : 2≤q) (occupied : IsFusible (q-1)) : ReachesInfiniteTranslate q
  | step {q a b : ℚ} (split : Split q a b) (earlier : ReachesInfiniteTranslate a) :
      ReachesInfiniteTranslate q

/-- Infinite left rank is equivalent to reaching an occupied translate
of a point at least one by following strict split operands. -/
theorem infinite_left_rank_iff_reaches_translate {q : ℚ} :
    InfiniteLeftRank q ↔ ReachesInfiniteTranslate q := by
  constructor
  · suffices descent : ∀ s : {t : ℚ // IsFusible t}, InfiniteLeftRank s.val → ReachesInfiniteTranslate s.val by
      intro rank
      exact descent ⟨q,rank 0⟩ rank
    intro s
    induction s using wellFounded_lt.induction with
    | h s rec =>
      intro rank
      rcases infinite_left_rank_iff_translate_or_split.mp rank with ⟨two,f⟩|⟨a,b,sp,ra⟩
      · exact .translate two f
      · exact .step sp (rec ⟨a,sp.left⟩ ((sp.operand (Or.inl rfl)).2) ra)
  · intro path
    induction path with
    | translate two occ => exact infinite_left_rank_iff_translate_or_split.mpr (Or.inl ⟨two,occ⟩)
    | step split _ rec => exact rec.fuse split

private theorem left_fuse_approach {q a b : ℚ} (sp : Split q a b) {t : ℚ} (tq : t<q) :
    max (b-1) (2*t-b-1)<a := by
  have := (abs_lt.mp sp.valid).1
  exact max_lt (by linarith) (by linarith [sp.value])

private theorem left_fuse_move {q a b x t : ℚ} (sp : Split q a b)
    (lo : max (b-1) (2*t-b-1)<x) (hi : x<a) (fx : IsFusible x) :
    Split ((x+b+1)/2) x b ∧ t<(x+b+1)/2 ∧ (x+b+1)/2<q := by
  have l := (le_max_left (b-1) (2*t-b-1)).trans_lt lo
  have r := (le_max_right (b-1) (2*t-b-1)).trans_lt lo
  have g : |x-b|<1 := by
    have := (abs_lt.mp sp.valid).2
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨⟨fx,sp.right,g,rfl⟩,by linarith,by linarith [sp.value]⟩

/-- Strict fusion propagates a cofinal sequence of infinite-rank points. -/
theorem InfiniteLeftAccumulation.fuse {q a b : ℚ} (acc : InfiniteLeftAccumulation a)
    (sp : Split q a b) : InfiniteLeftAccumulation q := by
  refine ⟨sp.value ▸ IsFusible.fuse _ _ sp.left sp.right sp.valid,?_⟩
  intro t tq
  obtain ⟨x,lo,hi,rx⟩ := acc.2 _ (left_fuse_approach sp tq)
  obtain ⟨s,tl,qu⟩ := left_fuse_move sp lo hi (rx 0)
  exact ⟨_,tl,qu,rx.fuse s⟩

/-- A strict split with a positive limit and an infinite-rank operand
already places the parent in the next left derivative. -/
theorem infinite_left_accumulation_of_split {q a b : ℚ} (sp : Split q a b)
    (la : Limit a) (rb : InfiniteLeftRank b) : InfiniteLeftAccumulation q := by
  refine ⟨sp.value ▸ IsFusible.fuse _ _ sp.left sp.right sp.valid,?_⟩
  intro t tq
  obtain ⟨x,lo,hi,fx⟩ := (Limit.hasLeftRank la).2 _ (left_fuse_approach sp tq)
  obtain ⟨s,tl,qu⟩ := left_fuse_move sp lo hi fx
  exact ⟨_,tl,qu,rb.fuse s.swap⟩

/-- Translating a limit greater than one gives a cofinal sequence of
infinite-rank points. -/
theorem add_one_infinite_left_accumulation {v : ℚ} (lim : Limit v) (one : 1<v) :
    InfiniteLeftAccumulation (v+1) := by
  refine ⟨add_one lim.1,?_⟩
  intro t tv
  obtain ⟨x,lo,hi,fx⟩ := (Limit.hasLeftRank lim).2 (max 1 (t-1)) (max_lt one (by linarith))
  have xl := (le_max_left 1 (t-1)).trans_lt lo
  have xt := (le_max_right 1 (t-1)).trans_lt lo
  exact ⟨x+1,by linarith,by linarith,add_one_every_left_rank fx xl.le⟩

open Theorem6 (Digits Ordered Point value bit bit_pos)

private theorem bottom_reference_value (v : ℚ) (n : ℕ) :
    ref (Theorem6.edge v n) v n=v+1-bit (hmax v+1+n) := by
  change partner v (Theorem6.S v) (Theorem6.edge v n) n=_
  rw [Theorem6.partner_eq,Theorem6.edge_eq]
  unfold Theorem6.Z bit gapOf
  ring

private theorem bottom_rank_split {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    Split (Theorem6.edge v n) (ref (Theorem6.edge v n) v n) (Splits.sj v (n+1)) := by
  obtain ⟨lg,eq⟩ := Theorem6.window_fusion (v := v) (n := n) le_rfl
    (Theorem6.edge_strict v (Nat.lt_succ_self n))
  have fr : IsFusible (ref (Theorem6.edge v n) v n) := by
    rw [bottom_reference_value]
    exact (fusH_window (fusH_hmax fv) (hmax v+1+n)).isFusible
  exact (show Split _ (Splits.sj v (n+1)) _ from ⟨(Splits.sj_fus fv _).1,fr,lg,eq⟩).swap

private theorem left_rank_two_fine_predecessor {v : ℚ} {k : ℕ} (rank : HasLeftRank 2 v)
    (one : 1<v) (fine : hmax v<k) : Limit (v-bit k) ∧ 1<v-bit k := by
  have fv := rank.fusible
  have gv := Splits.gridF fv fine.le
  have nv := rank.pred.no_succ
  have f : IsFusible (v-bit k) := limit_sub_grid fv (by linarith) nv gv
  have g : EnxLimit.Grid (v-bit k) k := gSub gv (gPow _ _ le_rfl)
  have sep := gStep (gOne (hmax v)) (Splits.gridF fv le_rfl) one
  have fine' := Theorem6.bit_lt fine
  have v1 : 1<v-bit k := by
    change 1+bit (hmax v)≤v at sep
    linarith
  have notCoarse : ¬EnxLimit.Grid (v-bit k) (k-1) := by
    intro h
    have d := gSub (Splits.gridF fv (show hmax v≤k-1 by omega)) h
    have d' : EnxLimit.Grid (bit k) (k-1) := by convert d using 1; ring
    apply Splits.not_grid_half (k-1)
    simpa only [show k-1+1=k by omega,bit] using d'
  refine ⟨⟨f,by linarith,?_⟩,v1⟩
  intro sc
  have lower : k≤hmax (v-bit k) := by
    by_contra! small
    exact notCoarse (Splits.gridF f (by omega))
  have upper : hmax (v-bit k)≤k := by
    by_contra! big
    exact RunLow32.not_succ_of_grid (show hmax (v-bit k)=(hmax (v-bit k)-1)+1 by omega)
      (gUp g (by omega)) sc
  have ht : hmax (v-bit k)=k := le_antisymm upper lower
  have e : v-bit k+2*gapOf (v-bit k)=v := by rw [Splits.two_gap,ht]; unfold bit; ring
  exact run_top_not_left_rank_two f (e.symm ▸ rank)

/-- At a successor-run window bottom, a rank-two anchor forces the next
left derivative above all finite ranks. -/
theorem successor_run_bottom_infinite_accumulation {v : ℚ} (rank : HasLeftRank 2 v)
    (one : 1<v) (b n : ℕ) :
    InfiniteLeftAccumulation (Theorem6.edge (Splits.sj v b) n) := by
  induction b generalizing n with
  | zero =>
    rw [RunWords.sj_zero]
    have pre := left_rank_two_fine_predecessor (k := hmax v+1+n) rank one (by omega)
    have acc := add_one_infinite_left_accumulation pre.1 pre.2
    have ac : InfiniteLeftAccumulation (ref (Theorem6.edge v n) v n) := by
      rw [bottom_reference_value]
      convert acc using 1; ring
    exact ac.fuse (bottom_rank_split rank.fusible n)
  | succ b rec =>
    have ac : InfiniteLeftAccumulation (ref (Theorem6.edge (Splits.sj v (b+1)) n) (Splits.sj v (b+1)) n) := by
      rw [successor_run_bottom_reference rank.fusible b n]
      exact rec (n+1)
    exact ac.fuse (bottom_rank_split (Splits.sj_fus rank.fusible (b+1)).1 n)

private theorem one_successor_gap {x : ℚ} (f : IsFusible x) (lo : 1<x) (hi : x<9/8) : False :=
  (succ_eq R2.one_fus).2 _ f ⟨lo,by
    change x<1+gapOf 1
    rwa [R2.gapOf_one,show (1:ℚ)+1/8=9/8 by norm_num]⟩

/-- There are no infinite-rank points strictly between two and 33/16. -/
theorem infinite_left_rank_gap_two {q : ℚ} (lo : 2<q) (hi : q<33/16) : ¬InfiniteLeftRank q := by
  intro rank
  rcases infinite_left_rank_iff_translate_or_split.mp rank with ⟨_,f⟩|⟨a,b,sp,ra⟩
  · exact one_successor_gap f (by linarith) (by linarith)
  · have a2 := infinite_left_rank_ge_two ra
    have aq := (sp.operand (Or.inl rfl)).2
    have sum := sp.value
    exact one_successor_gap sp.right (by linarith) (by linarith)

/-- The infinite-rank split need not realize the maximal tree height, even
when the parent cannot be written as an occupied translate by one. -/
theorem infinite_rank_split_may_miss_height :
    InfiniteLeftRank (33/16:ℚ) ∧ ¬InfiniteLeftAccumulation (33/16:ℚ) ∧ ¬IsFusible ((33/16:ℚ)-1) ∧
      11≤hmax (33/16:ℚ) ∧
      (∀ a b : ℚ, Split (33/16:ℚ) a b → (InfiniteLeftRank a ∨ InfiniteLeftRank b) →
        max (hmax a) (hmax b)=9) := by
  have s9 : (1:ℚ)+gapOf 1=9/8 := by norm_num [R2.gapOf_one]
  have f9 := s9 ▸ (succ_eq R2.one_fus).1
  have h9 : hmax (9/8:ℚ)=3 := by
    rw [←s9]
    change hmax ((1:ℚ)+1/2^(hmax 1+1))=3
    rw [hmax_succ R2.one_fus,R2.hmax_one_eq]
  have f2 : IsFusible (2:ℚ) := Band.two_limit'.1
  have hr2 : InfiniteLeftRank (2:ℚ) := by
    intro n
    simpa only [one_add_one_eq_two] using add_one_every_left_rank R2.one_fus le_rfl n
  have sp : Split (33/16:ℚ) 2 (9/8) := ⟨f2,f9,by norm_num,by norm_num⟩
  have w : Digits [4] := ⟨by simp [Ordered],by simp⟩
  have eq : Point 1 [4]=(31/16:ℚ) := by norm_num [Point,value,bit]
  have v : IsFusible (Point 1 [4]) := (Theorem6.level_one_height w).1.mpr (by decide)
  have h := (Theorem6.level_one_height w).2.2 v
  have h31 : hmax (31/16:ℚ)=10 := by simpa [eq,Theorem6.endBit] using h
  have f19 : IsFusible (19/16:ℚ) := by
    have fv := (Splits.sj_fus R2.one_fus 2).1
    rwa [Splits.sj_c,R2.gapOf_one,R2.hmax_one_eq,show (1:ℚ)+2*(1/8)-1/2^(2+2)=19/16 by norm_num] at fv
  have hlarge := (Splits.fuse_lb (eq ▸ v) f19 (by norm_num) (show (33/16:ℚ)=(31/16+19/16+1)/2 by norm_num)).2.1
  have only (a b : ℚ) (split : Split (33/16:ℚ) a b) (r : InfiniteLeftRank a) :
      max (hmax a) (hmax b)=9 := by
    have a2 := infinite_left_rank_ge_two r
    have aq := (split.operand (Or.inl rfl)).2
    have val := split.value
    have eqb : b=9/8 := by
      have bound : b≤9/8 := by linarith
      exact bound.eq_or_lt.resolve_right (one_successor_gap split.right (by linarith))
    have eqa : a=2 := by linarith
    rw [eqb,eqa,Theorem6.LemmaT.hmax_two,h9]
    decide
  have noAcc : ¬InfiniteLeftAccumulation (33/16:ℚ) := by
    intro acc
    obtain ⟨x,lo,hi,rank⟩ := acc.2 2 (by norm_num)
    exact infinite_left_rank_gap_two lo hi rank
  refine ⟨hr2.fuse sp,noAcc,fun f => one_successor_gap f (by norm_num) (by norm_num),by omega,?_⟩
  intro a b sp rank
  rcases rank with ra|rb
  · exact only a b sp ra
  · simpa only [max_comm] using only b a sp.swap rb

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.left_rank_attained_in_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_left_rank_iff_translate_or_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_left_rank_iff_reaches_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.successor_run_bottom_infinite_accumulation
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_split_may_miss_height
