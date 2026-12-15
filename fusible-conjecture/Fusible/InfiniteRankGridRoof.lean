module

public import Fusible.InfiniteLeftRank
public import Fusible.AllFiniteRankProfile

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_le bit_succ)
noncomputable section

/-- Earlier strict-window preservation of infinite rank. This hypothesis
does not require height or membership transport at finite-rank points. -/
def EarlierStrictOmegaTransfer (P : ℚ) : Prop :=
  ∀ {v x : ℚ} {n : ℕ}, IsFusible v → Theorem6.edge v n<x →
    x<Theorem6.edge v (n+1) → x<P → InfiniteLeftRank x → InfiniteLeftRank (ref x v n)

theorem earlier_strict_omega_transfer_of_ih {P : ℚ} (ih : IH P) :
    EarlierStrictOmegaTransfer P :=
  fun fv lo hi xp rank i => rank_push_reference fv ih i lo hi xp.le (rank i)

private theorem two_on_grid (k : ℕ) : EnxLimit.Grid (2:ℚ) k := by
  simpa only [one_add_one_eq_two] using gAdd (gOne k) (gOne k)

private theorem grid_step_occupied {x : ℚ} {k : ℕ} (fx : IsFusible x)
    (g : EnxLimit.Grid x k) (cap : k≤hmax x) : IsFusible (x+bit k) := by
  have gg := gAdd g (gPow k k le_rfl)
  have b : gapOf x≤bit k := bit_le (by omega : k≤hmax x+1)
  exact Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg,bit_pos k])
    (by change x+bit k-bit k<x+gapOf x; linarith [gapOf_pos x])
    (by change x+gapOf x<x+bit k+bit k; linarith [bit_pos k])

private theorem grid_next_on_previous {x : ℚ} {d : ℕ} (g : EnxLimit.Grid x (d+1))
    (ng : ¬ EnxLimit.Grid x d) : EnxLimit.Grid (x+bit (d+1)) d := by
  obtain ⟨j,eq⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with even|odd
  · exfalso
    apply ng
    have e : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast (show j=2*(j/2) by omega)
    exact ⟨j/2,by rw [eq,e,pow_succ]; ring⟩
  · have e : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
    refine ⟨j/2+1,?_⟩
    rw [eq,e,pow_succ]
    unfold bit
    rw [pow_succ]
    push_cast
    ring

private theorem bottom_right_neighbor_infinite {x : ℚ} {d : ℕ} (rank : InfiniteLeftRank x)
    (g : EnxLimit.Grid x (d+1)) (ng : ¬EnxLimit.Grid x d) (bot : Theorem6.Bottom x) :
    InfiniteLeftRank (x+bit (d+1)) := by
  obtain ⟨v,n,fv,e⟩ := bot
  have x2 := infinite_left_rank_ge_two rank
  have v1 : 1≤v := by
    by_contra! small
    have s1 : S v≤1 := by
      by_contra! bad
      exact (succ_eq fv).2 1 R2.one_fus ⟨small,bad⟩
    rw [e] at x2
    change v+gapOf v+1-gapOf v/2^n≥2 at x2
    change v+gapOf v≤1 at s1
    linarith [div_pos (gapOf_pos v) (show (0:ℚ)<2^n by positivity)]
  cases n with
  | zero =>
    rw [Theorem6.edge_zero] at e
    have gv : EnxLimit.Grid v (d+1) := by
      convert gSub g (gOne (d+1)) using 1
      linarith
    have cap : d+1≤hmax v := by
      by_contra! bad
      exact ng (by rw [e]; exact gAdd (gridF fv (by omega)) (gOne d))
    have next := grid_step_occupied fv gv cap
    have target : x+bit (d+1)=(v+bit (d+1))+1 := by linarith
    rw [target]
    exact add_one_every_left_rank next (v1.trans (le_add_of_nonneg_right (bit_pos _).le))
  | succ n =>
    let M := hmax v+1+(n+1)
    have edge : x=S v+1-bit M := by
      rw [e,Theorem6.edge_eq]
      unfold Theorem6.Z
      change v+2*gapOf v+1-gapOf v-bit M=S v+1-bit M
      dsimp only [S]; ring
    have gs : EnxLimit.Grid (S v+1) (M-1) := by
      have h : hmax (S v)=hmax v+1 := hmax_succ fv
      exact gAdd (gridF (succ_eq fv).1 (by change hmax (S v)≤M-1; rw [h]; dsimp [M]; omega)) (gOne _)
    have gM : EnxLimit.Grid x M := by
      rw [edge]
      exact gSub (gUp gs (by omega)) (gPow _ _ le_rfl)
    have nM : ¬EnxLimit.Grid x (M-1) := by
      intro gc
      have hEq : (S v+1)-x=bit (M-1+1) := by
        rw [edge,show M-1+1=M by dsimp [M]; omega]
        ring
      exact not_grid_half _ (hEq ▸ gSub gs gc)
    have eqM : M=d+1 := by
      apply le_antisymm
      · by_contra! tooSmall; exact nM (gUp g (by omega))
      · by_contra! tooLarge; exact ng (gUp gM (by omega))
    have target : x+bit (d+1)=S v+1 := by rw [← eqM,edge]; ring
    rw [target]
    exact add_one_every_left_rank (succ_eq fv).1 (by change 1≤v+gapOf v; linarith [gapOf_pos v])

/-- At an infinite-rank point the next point on its reduced denominator
grid still has every finite left rank, provided that it is in the current
induction range. At a chart boundary it is a left endpoint of the next strip. -/
theorem infinite_rank_exact_grid_neighbor_of_omega_transfer {P : ℚ}
    (transfer : EarlierStrictOmegaTransfer P) :
    ∀ x : ℚ, InfiniteLeftRank x → ∀ d, EnxLimit.Grid x (d+1) →
      ¬ EnxLimit.Grid x d → x+bit (d+1)≤P → InfiniteLeftRank (x+bit (d+1)) := by
  suffices aux : ∀ s : {z : ℚ // IsFusible z}, InfiniteLeftRank s.val → ∀ d,
      EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d →
      s.val+bit (d+1)≤P → InfiniteLeftRank (s.val+bit (d+1)) by
    exact fun x r => aux ⟨x,r 0⟩ r
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro rank d gx ng cap
    let x := s.val
    let z := x+bit (d+1)
    change InfiniteLeftRank x at rank
    change z≤P at cap
    change InfiniteLeftRank z
    by_cases bottom : Theorem6.Bottom x
    · exact bottom_right_neighbor_infinite rank gx ng bottom
    have x2 := infinite_left_rank_ge_two rank
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 bottom
    let v := base x
    let n := idx x
    change IsFusible v at fv
    let r := ref x v n
    let M := hmax v+1+n
    let c := sj v (n+1)
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have notB : ¬Bottom x := by
      rintro ⟨a,b,j,h,eq⟩
      have eb : b=S a := succ_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1
      subst b
      exact bottom ⟨a,j,h.1,by simpa [Theorem6.edge,TheoremC.edge,S] using eq⟩
    have ls : LeastGrid x (d+1) := ⟨gx,fun k hk g => ng (gUp g (by omega))⟩
    have rg : LeastGrid r d := by
      have rr := (interior_grid_step x2 notB ls).2
      simpa only [T_eq iv,Nat.add_sub_cancel] using rr
    obtain ⟨dp,_⟩ := ref_scale_and_lower fv v1 lo hi rg.1
    have geo := interior_deficit_geometry lo hi
    change 0<v+1-r ∧ v+1-r<bit M ∧ S v+1-x=(bit M+(v+1-r))/2 at geo
    have mc : M<d := by
      by_contra! bad
      have gv : EnxLimit.Grid (v+1) M := gAdd (gridF fv (by dsimp [M]; omega)) (gOne _)
      have step := gStep (gUp rg.1 bad) gv (by linarith [geo.1] : r<v+1)
      change r+bit M≤v+1 at step
      linarith [geo.2.1]
    have vgrid : EnxLimit.Grid (v+1) d := gAdd (gridF fv (by dsimp [M] at mc; omega)) (gOne _)
    have rs : r+bit d≤v+1 := gStep rg.1 vgrid (by linarith [geo.1] : r<v+1)
    have cr : c=v+2*gapOf v-bit M := by
      dsimp only [c,M]
      rw [Theorem6.sj_bit,show hmax v+(n+1)=hmax v+1+n by omega]
    have eq := (Theorem6.window_fusion lo.le hi).2
    change (c+r+1)/2=x at eq
    have zdef : z=(c+(r+bit d)+1)/2 := by dsimp only [z]; rw [bit_succ d]; linarith
    have ht := bit_le (by dsimp [M]; omega : hmax v+1≤M)
    change bit M≤gapOf v at ht
    have edgeRight : Theorem6.edge v (n+1)=(c+(v+1)+1)/2 := by
      rw [Theorem6.edge_eq,show hmax v+1+(n+1)=M+1 by omega,bit_succ M]
      unfold Theorem6.Z
      change v+2*gapOf v+1-gapOf v-bit M/2=(c+(v+1)+1)/2
      linarith
    rcases rs.eq_or_lt with atTop|under
    · have e : z=Theorem6.edge v (n+1) := by rw [zdef,atTop,edgeRight]
      intro i
      by_contra! no
      exact finite_rank_not_bottom (by dsimp only [z]; linarith [bit_pos (d+1)] : 2≤z)
        no ⟨v,n+1,fv,e⟩
    · have behind : r+bit d<z := by rw [zdef]; linarith [gapOf_pos v]
      have xl : x<P := lt_of_lt_of_le (by dsimp only [z]; linarith [bit_pos (d+1)]) cap
      have rankr : InfiniteLeftRank r := transfer fv lo hi xl rank
      have rlt : r<x := (Theorem6.Interior.step fv (by linarith) lo hi).descends
      have rgrid : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using rg.1
      have rmiss : ¬EnxLimit.Grid r (d-1) := rg.2 _ (by omega)
      have rec_r := rec ⟨r,rankr 0⟩ rlt rankr (d-1) rgrid rmiss
        (by rw [Nat.sub_add_cancel dp]; exact behind.le.trans cap)
      rw [Nat.sub_add_cancel dp] at rec_r
      have ez : ref z v n=r+bit d := by
        change ref (x+bit (d+1)) v n=ref x v n+bit d
        unfold ref partner
        rw [bit_succ]
        ring
      have zlo : Theorem6.edge v n<z := lo.trans (by dsimp only [z]; linarith [bit_pos (d+1)])
      have zhi : z<Theorem6.edge v (n+1) := by rw [zdef,edgeRight]; linarith
      exact fun j => rank_pull_reference fv j zlo zhi (ez.symm ▸ rec_r j)

/-- At any coarser scale, a cell containing an infinite-rank point has an
infinite-rank right roof. No bound on that interior point's height is needed. -/
theorem infinite_rank_round_up_to_grid_roof_of_omega_transfer {P roof : ℚ} {d : ℕ}
    (transfer : EarlierStrictOmegaTransfer P)
    (gy : EnxLimit.Grid roof d) (top : roof≤P) {x : ℚ}
    (lo : roof-bit d<x) (hi : x≤roof) (rank : InfiniteLeftRank x) : InfiniteLeftRank roof := by
  suffices key : ∀ k x, EnxLimit.Grid x k → roof-bit d<x → x≤roof →
      InfiniteLeftRank x → InfiniteLeftRank roof by
    exact key _ x (gridF (rank 0) le_rfl) lo hi rank
  intro k
  induction k with
  | zero =>
    intro x g lo le r
    rcases le.eq_or_lt with e|lt
    · exact e ▸ r
    · have b := gStep (gUp g (Nat.zero_le d)) gy lt
      change x+bit d≤roof at b
      linarith
  | succ k rec =>
    intro x g lo le r
    rcases le.eq_or_lt with eq|lt
    · exact eq ▸ r
    by_cases coarse : EnxLimit.Grid x k
    · exact rec _ coarse lo le r
    have dk : d≤k+1 := by
      by_contra! bad
      have b := gStep (gUp g bad.le) gy lt
      change x+bit d≤roof at b
      linarith
    have next : x+bit (k+1)≤roof := gStep g (gUp gy dk) lt
    have nr := infinite_rank_exact_grid_neighbor_of_omega_transfer transfer x r k g coarse (next.trans top)
    exact rec _ (grid_next_on_previous g coarse) (lo.trans (lt_add_of_pos_right _ (bit_pos _))) next nr

theorem infinite_rank_exact_grid_neighbor {P : ℚ} (ih : IH P) :
    ∀ x : ℚ, InfiniteLeftRank x → ∀ d, EnxLimit.Grid x (d+1) →
      ¬ EnxLimit.Grid x d → x+bit (d+1)≤P → InfiniteLeftRank (x+bit (d+1)) :=
  infinite_rank_exact_grid_neighbor_of_omega_transfer (earlier_strict_omega_transfer_of_ih ih)

theorem infinite_rank_round_up_to_grid_roof {P roof : ℚ} {d : ℕ} (ih : IH P)
    (gy : EnxLimit.Grid roof d) (top : roof≤P) {x : ℚ}
    (lo : roof-bit d<x) (hi : x≤roof) (rank : InfiniteLeftRank x) : InfiniteLeftRank roof :=
  infinite_rank_round_up_to_grid_roof_of_omega_transfer (earlier_strict_omega_transfer_of_ih ih)
    gy top lo hi rank

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_exact_grid_neighbor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_round_up_to_grid_roof
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_round_up_to_grid_roof_of_omega_transfer
