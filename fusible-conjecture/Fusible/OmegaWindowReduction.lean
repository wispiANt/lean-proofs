module

public import Fusible.ExactOmegaHeight

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Forward preservation of infinite left rank at one strict chart input. -/
def StrictOmegaPreservedAt (x : ℚ) : Prop :=
  ∀ v n, IsFusible v → Theorem6.edge v n<x → x<Theorem6.edge v (n+1) →
    InfiniteLeftRank x → InfiniteLeftRank (ref x v n)

private theorem not_strict_omega_preserved_at {x : ℚ} :
    ¬StrictOmegaPreservedAt x ↔
      ∃ v n, IsFusible v ∧ Theorem6.edge v n<x ∧ x<Theorem6.edge v (n+1) ∧
        InfiniteLeftRank x ∧ ¬InfiniteLeftRank (ref x v n) := by
  unfold StrictOmegaPreservedAt
  push Not
  rfl

private theorem window_affine {v x y : ℚ} {n : ℕ} :
    ref y v n=ref x v n+2*(y-x) := by
  unfold ref partner
  ring

/-- Reverse infinite-rank transport uses occupied references alone. -/
theorem strict_reference_pulls_infinite_rank {v x : ℚ} {n : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (rank : InfiniteLeftRank (ref x v n)) : InfiniteLeftRank x :=
  fun i => rank_pull_reference fv i lo hi (rank i)

/-- Reverse transport of cofinal infinite-rank points requires no induction. -/
theorem strict_reference_pulls_infinite_accumulation {v x : ℚ} {n : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (acc : InfiniteLeftAccumulation (ref x v n)) : InfiniteLeftAccumulation x := by
  refine ⟨Theorem6.inverse_window fv lo.le hi acc.1,?_⟩
  intro t tx
  let cutoff := max t (Theorem6.edge v n)
  have cu : cutoff<x := max_lt tx lo
  have aff : ref cutoff v n=ref x v n+2*(cutoff-x) := window_affine
  obtain ⟨y,yl,yh,rank⟩ := acc.2 (ref cutoff v n) (by linarith)
  let w := x+(y-ref x v n)/2
  have eq : ref w v n=y := by rw [window_affine (x := x)]; dsimp [w]; ring
  have cw : cutoff<w := by dsimp [w]; linarith
  have wx : w<x := by dsimp [w]; linarith
  have wl := (le_max_right t (Theorem6.edge v n)).trans_lt cw
  exact ⟨w,(le_max_left t (Theorem6.edge v n)).trans_lt cw,wx,
    strict_reference_pulls_infinite_rank fv wl (wx.trans hi) (eq.symm ▸ rank)⟩

private theorem left_accumulation_occupied {r : ℚ}
    (near : ∀ t<r, ∃ y, t<y ∧ y<r ∧ InfiniteLeftRank y) : IsFusible r := by
  have lim : LeftLim (r:ℝ) := by
    intro ε hε
    obtain ⟨t,tl,th⟩ := exists_rat_btwn (show (r:ℝ)-ε<(r:ℝ) by linarith)
    obtain ⟨y,lo,hi,rank⟩ := near t (by exact_mod_cast th)
    exact ⟨y,rank 0,tl.trans (by exact_mod_cast lo),by exact_mod_cast hi⟩
  obtain ⟨y,fy,eq⟩ := closed lim
  exact (Rat.cast_injective eq) ▸ fy

theorem InfiniteLeftAccumulation.infinite {r : ℚ} (rank : InfiniteLeftAccumulation r) :
    InfiniteLeftRank r := by
  intro i
  cases i with
  | zero => exact rank.1
  | succ i =>
    refine ⟨rank.1,?_⟩
    intro t tr
    obtain ⟨y,lo,hi,h⟩ := rank.2 t tr
    exact ⟨y,lo,hi,h i⟩

/-- At an accumulation of infinite-rank points, earlier infinite-rank
transport suffices. No ordinary height or finite-rank transport is used. -/
theorem strict_reference_pushes_infinite_accumulation {v x : ℚ} {n : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (earlier : ∀ y<x, InfiniteLeftRank y → StrictOmegaPreservedAt y)
    (acc : InfiniteLeftAccumulation x) : InfiniteLeftAccumulation (ref x v n) := by
  have near : ∀ t<ref x v n, ∃ y, t<y ∧ y<ref x v n ∧ InfiniteLeftRank y := by
    intro t tr
    let threshold := max (Theorem6.edge v n) (x+(t-ref x v n)/2)
    have less : threshold<x := max_lt lo (by linarith)
    obtain ⟨y,yl,yx,ry⟩ := acc.2 threshold less
    have edge : Theorem6.edge v n<y := (le_max_left _ _).trans_lt yl
    have raw := (le_max_right (Theorem6.edge v n) (x+(t-ref x v n)/2)).trans_lt yl
    have affine : ref y v n=ref x v n+2*(y-x) := window_affine
    exact ⟨ref y v n,by linarith,by linarith,earlier y yx ry v n fv edge (yx.trans hi) ry⟩
  exact ⟨left_accumulation_occupied near,near⟩

/-- To prove strict-chart preservation of infinite left rank it suffices
to prove it at points isolated from the left in the infinite-rank set. -/
theorem strict_omega_preservation_iff_exact :
    (∀ x, StrictOmegaPreservedAt x) ↔ (∀ x, ExactOmega x → StrictOmegaPreservedAt x) := by
  constructor
  · exact fun all x _ => all x
  · intro exactCase
    suffices aux : ∀ x : {z : ℚ // IsFusible z}, StrictOmegaPreservedAt x.val by
      intro x v n fv lo hi rank
      exact aux ⟨x,rank 0⟩ v n fv lo hi rank
    intro x
    induction x using wellFounded_lt.induction with
    | h x rec =>
      intro v n fv lo hi rank
      by_cases acc : InfiniteLeftAccumulation x.val
      · have earlier (y : ℚ) (yx : y<x.val) (ry : InfiniteLeftRank y) :
            StrictOmegaPreservedAt y := rec ⟨y,ry 0⟩ yx
        exact (strict_reference_pushes_infinite_accumulation fv lo hi earlier acc).infinite
      · exact exactCase x.val ⟨rank,acc⟩ v n fv lo hi rank

/-- Any marked strict fusion at an exact-omega parent has an exact-omega
child and a successor mate. -/
theorem ExactOmega.split_child_and_successor {q a b : ℚ} (rq : ExactOmega q)
    (s : Split q a b) (ra : InfiniteLeftRank a) : ExactOmega a ∧ IsSucc b := by
  refine ⟨⟨ra,fun acc => rq.2 (acc.fuse s)⟩,?_⟩
  by_contra! notSucc
  have a2 := infinite_left_rank_ge_two ra
  have bpos : 0<b := by linarith [(abs_lt.mp s.valid).2]
  exact rq.2 (infinite_left_accumulation_of_split s.swap ⟨s.right,bpos,notSucc⟩ ra)

/-- A marked chain terminating at two, with a successor at each
unmarked arm. -/
inductive OmegaSuccessorTrace : ℚ → Prop where
  | two : OmegaSuccessorTrace 2
  | step {q a b : ℚ} : Split q a b → IsSucc b → OmegaSuccessorTrace a →
      OmegaSuccessorTrace q

theorem ExactOmega.reaches_two_with_successors {q : ℚ} (rank : ExactOmega q) :
    OmegaSuccessorTrace q := by
  suffices aux : ∀ x : {z : ℚ // IsFusible z}, ExactOmega x.val → OmegaSuccessorTrace x.val by
    exact aux ⟨q,rank.1 0⟩ rank
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro rank
    rcases infinite_left_rank_iff_translate_or_split.mp rank.1 with ⟨two,fx⟩|⟨a,b,s,ra⟩
    · have eq : x.val=2 := by
        apply le_antisymm _ two
        by_contra! gt
        have acc := translate_accumulates fx (by linarith : 1<x.val-1)
        exact rank.2 (by simpa using acc)
      rw [eq]
      exact .two
    · obtain ⟨qa,sb⟩ := rank.split_child_and_successor s ra
      exact .step s sb (rec ⟨a,s.left⟩ ((s.operand (Or.inl rfl)).2) qa)

/-- Strict canonical images of the bottoms over one. -/
inductive CanonicalOmegaTrace : ℚ → Prop where
  | seed (n : ℕ) : CanonicalOmegaTrace (Theorem6.edge 1 n)
  | step {r x : ℚ} : StrictRankEdge r x → CanonicalOmegaTrace r → CanonicalOmegaTrace x

/-- Earlier infinite-rank preservation forces every earlier exact-omega
point to have a canonical trace ending at a window bottom over one. -/
theorem exact_omega_canonical_trace {P x : ℚ}
    (earlier : ∀ y<P, InfiniteLeftRank y → StrictOmegaPreservedAt y)
    (xp : x<P) (rank : ExactOmega x) : CanonicalOmegaTrace x := by
  suffices aux : ∀ x : {z : ℚ // IsFusible z}, x.val<P → ExactOmega x.val →
      CanonicalOmegaTrace x.val by
    exact aux ⟨x,rank.1 0⟩ xp rank
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro xP rank
    have x2 := infinite_left_rank_ge_two rank.1
    rcases x2.eq_or_lt with atTwo|x2'
    · have eq : x.val=Theorem6.edge 1 0 := by rw [Theorem6.edge_zero,←atTwo]; norm_num
      exact eq.symm ▸ .seed 0
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,eq⟩ := bot
      have one := bottom_one_of_exact_omega rank x2' fv eq
      rw [eq,one]
      exact .seed n
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 bot
    let r := ref x.val (base x.val) (idx x.val)
    have rRank : InfiniteLeftRank r := earlier _ xP rank.1 _ _ fv lo hi rank.1
    have rExact : ExactOmega r :=
      ⟨rRank,fun acc => rank.2 (strict_reference_pulls_infinite_accumulation fv lo hi acc)⟩
    have rlt : r<x.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    exact .step ⟨_,_,fv,v1,lo,hi,rfl⟩ (rec ⟨r,rRank 0⟩ rlt (rlt.trans xP) rExact)

/-- A least failure of strict-window infinite-rank transport has an
exact-omega marked arm with an earlier canonical trace and a successor
mate. The induction hypothesis concerns only infinite rank. -/
theorem first_strict_omega_failure_reduction (failure : ¬∀ x, StrictOmegaPreservedAt x) :
    ∃ x v n, ExactOmega x ∧ IsFusible v ∧ Theorem6.edge v n<x ∧
      x<Theorem6.edge v (n+1) ∧ ¬InfiniteLeftRank (ref x v n) ∧
      (∀ y<x, InfiniteLeftRank y → StrictOmegaPreservedAt y) ∧
      ∃ a b, Split x a b ∧ ExactOmega a ∧ CanonicalOmegaTrace a ∧ IsSucc b := by
  classical
  obtain ⟨q,fail⟩ := not_forall.mp failure
  let bad : Set ℚ := {x | InfiniteLeftRank x ∧ ¬StrictOmegaPreservedAt x}
  obtain ⟨_,_,_,_,_,qr,_⟩ := not_strict_omega_preserved_at.mp fail
  have ne : bad.Nonempty := ⟨q,qr,fail⟩
  have wf : bad.IsWF := isWF_fusible.mono fun _ h => h.1 0
  let x := wf.min ne
  obtain ⟨xr,xfail⟩ := wf.min_mem ne
  obtain ⟨v,n,fv,lo,hi,_,refFail⟩ := not_strict_omega_preserved_at.mp xfail
  have early (y : ℚ) (yx : y<x) (ry : InfiniteLeftRank y) : StrictOmegaPreservedAt y := by
    by_contra! badY
    exact wf.not_lt_min ne (show y∈bad from ⟨ry,badY⟩) yx
  have ex : ExactOmega x := ⟨xr,fun acc =>
    refFail (strict_reference_pushes_infinite_accumulation fv lo hi early acc).infinite⟩
  have noTranslate : ¬IsFusible (x-1) := by
    have loWidth : gapOf v/2^n≤gapOf v :=
      div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
    have hiWidth : 0<gapOf v/2^(n+1) := div_pos (gapOf_pos v) (by positivity)
    change v+gapOf v+1-gapOf v/2^n<x at lo
    change x<v+gapOf v+1-gapOf v/2^(n+1) at hi
    intro f
    exact (succ_eq fv).2 _ f ⟨by linarith,by change x-1<v+gapOf v; linarith⟩
  obtain ⟨a,b,split,ra⟩ := infinite_left_rank_attained_in_split
    (by linarith [infinite_left_rank_ge_two xr]) noTranslate xr
  obtain ⟨aExact,bSucc⟩ := ex.split_child_and_successor split ra
  have trace := exact_omega_canonical_trace early ((split.operand (Or.inl rfl)).2) aExact
  exact ⟨x,v,n,ex,fv,lo,hi,refFail,early,a,b,split,aExact,trace,bSucc⟩

/-- A strict chart can preserve infinite rank even though a given marked
child is neither in the reference's least-grid cell nor an operand in
any split of the reference. -/
theorem strict_omega_transfer_needs_new_marked_child :
    IsFusible (9/8:ℚ) ∧
    Theorem6.edge (9/8:ℚ) 0<(275/128:ℚ) ∧ (275/128:ℚ)<Theorem6.edge (9/8:ℚ) 1 ∧
    Split (275/128:ℚ) (33/16) (79/64) ∧ InfiniteLeftRank (33/16:ℚ) ∧
    ref (275/128:ℚ) (9/8) 0=135/64 ∧ InfiniteLeftRank (135/64:ℚ) ∧
    EnxLimit.Grid (135/64:ℚ) 6 ∧ ¬EnxLimit.Grid (135/64:ℚ) 5 ∧
    (33/16:ℚ)≤135/64-Theorem6.bit 6 ∧
    (¬∃ b, Split (135/64:ℚ) (33/16) b) ∧
    (33/16:ℚ)=Theorem6.edge 1 1 ∧ ¬InfiniteLeftRank (ref (33/16:ℚ) 1 1) := by
  have s9 : (1:ℚ)+gapOf 1=9/8 := by norm_num [R2.gapOf_one]
  have f9 := s9 ▸ (succ_eq R2.one_fus).1
  have h9 : hmax (9/8:ℚ)=3 := by
    rw [←s9]
    change hmax ((1:ℚ)+1/2^(hmax 1+1))=3
    rw [hmax_succ R2.one_fus,R2.hmax_one_eq]
  have g9 : gapOf (9/8:ℚ)=1/16 := by norm_num [gapOf,h9]
  have f39 : IsFusible (39/32:ℚ) := by
    have wd : Theorem6.Digits [1,2,5] := by
      norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
    have value : Theorem6.Point 1 [1,2,5]=(39/32:ℚ) := by
      norm_num [Theorem6.Point,Theorem6.value,Theorem6.bit]
    exact value ▸ (Theorem6.level_one_height wd).1.mpr (by decide)
  have f79 : IsFusible (79/64:ℚ) := by
    have wd : Theorem6.Digits [1,2,6] := by
      norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
    have value : Theorem6.Point 1 [1,2,6]=(79/64:ℚ) := by
      norm_num [Theorem6.Point,Theorem6.value,Theorem6.bit]
    exact value ▸ (Theorem6.level_one_height wd).1.mpr (by decide)
  have rank33 := infinite_rank_split_may_miss_height.1
  have two : InfiniteLeftRank (2:ℚ) := by
    intro n
    simpa only [one_add_one_eq_two] using add_one_every_left_rank R2.one_fus le_rfl n
  have fo : ¬IsFusible (37/32:ℚ) := by
    have wd : Theorem6.Digits [1,2,4,5] := by
      norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
    have value : Theorem6.Point 1 [1,2,4,5]=(37/32:ℚ) := by
      norm_num [Theorem6.Point,Theorem6.value,Theorem6.bit]
    intro f
    have contradiction := (Theorem6.level_one_height wd).1.mp (value.symm ▸ f)
    norm_num at contradiction
  have h135 := two.fuse (show Split (135/64:ℚ) 2 (39/32) from
    ⟨two 0,f39,by norm_num,by norm_num⟩)
  refine ⟨f9,?_,?_,⟨rank33 0,f79,by norm_num,by norm_num⟩,rank33,?_,h135,
    ⟨135,by norm_num⟩,?_,by norm_num [Theorem6.bit],?_,?_,?_⟩
  · rw [Theorem6.edge_zero]; norm_num
  · unfold Theorem6.edge Theorem6.S
    rw [g9]
    norm_num
  · unfold ref partner S
    rw [g9]
    norm_num
  · rintro ⟨j,eq⟩
    norm_num at eq
    have e : (135:ℚ)=2*j := by linarith
    have ej : (135:ℤ)=2*j := by exact_mod_cast e
    omega
  · rintro ⟨b,s⟩
    have e : b=37/32 := by linarith [s.value]
    exact fo (e ▸ s.right)
  · unfold Theorem6.edge Theorem6.S
    norm_num [R2.gapOf_one]
  · have e : ref (33/16:ℚ) 1 1=31/16 := by unfold ref partner S; norm_num [R2.gapOf_one]
    rw [e]
    intro rank
    have bound := infinite_left_rank_ge_two rank
    norm_num at bound

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_preservation_iff_exact
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ExactOmega.split_child_and_successor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ExactOmega.reaches_two_with_successors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_canonical_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_strict_omega_failure_reduction
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_transfer_needs_new_marked_child
