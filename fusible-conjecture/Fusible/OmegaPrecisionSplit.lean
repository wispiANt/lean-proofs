module

public import Fusible.InfiniteRankRounding
public import Fusible.OmegaWindowReduction

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- An infinite-rank point that is neither a translate nor on the
previous grid has a marked split entirely on the previous grid. -/
theorem infinite_rank_previous_grid_split_of_rounding {q : ℚ} {d : ℕ}
    (roundOmega : ∀ {x roof : ℚ}, InfiniteLeftRank x → EnxLimit.Grid roof d →
      x≤roof → roof<x+Theorem6.bit d → InfiniteLeftRank roof)
    (rank : InfiniteLeftRank q) (gq : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d)
    (nt : ¬IsFusible (q-1)) :
    ∃ A B, Split q A B ∧ InfiniteLeftRank A ∧ EnxLimit.Grid A d ∧ EnxLimit.Grid B d := by
  have q2 := infinite_left_rank_ge_two rank
  obtain ⟨a,b,s,ra⟩ := infinite_left_rank_attained_in_split (by linarith) nt rank
  let D : ℚ := 2^d
  have dp : 0<D := by dsimp [D]; positivity
  let A : ℚ := (⌈a*D⌉:ℚ)/D
  let B : ℚ := 2*q-1-A
  have ga : EnxLimit.Grid A d := ⟨⌈a*D⌉,rfl⟩
  have gaLower : a≤A := (le_div_iff₀ dp).mpr (Int.le_ceil _)
  have gaUpper : A<a+Theorem6.bit d := by
    apply (div_lt_iff₀ dp).mpr
    change (⌈a*D⌉:ℚ)<(a+1/D)*D
    rw [add_mul,one_div_mul_cancel dp.ne']
    exact Int.ceil_lt_add_one _
  have big := roundOmega ra ga gaLower gaUpper
  have gq₂ : EnxLimit.Grid (2*q) d := by
    obtain ⟨i,eq⟩ := gq
    exact ⟨i,by rw [eq,pow_succ]; ring⟩
  have sum : EnxLimit.Grid (2*q-1) d := gSub gq₂ (gOne d)
  have gb : EnxLimit.Grid B d := gSub sum ga
  have qa : A<q := by
    by_contra! beyond
    have eq : q<A := lt_of_le_of_ne beyond fun e => ng (e.symm ▸ ga)
    have step := gStep gq (gUp ga (Nat.le_succ _)) eq
    change q+Theorem6.bit (d+1)≤A at step
    have bitEq := Theorem6.bit_succ d
    have small : q-Theorem6.bit (d+1)<a := by linarith
    have bAbove : q-1<b := by linarith [(abs_lt.mp s.valid).2,s.value]
    have gf : EnxLimit.Grid (q-1) (d+1) := gSub gq (gOne _)
    apply nt
    exact Shape.rounded s.right gf (by linarith)
      (by change q-1-Theorem6.bit (d+1)<b; linarith [Theorem6.bit_pos (d+1)])
      (by change b<q-1+Theorem6.bit (d+1); linarith [s.value])
  have qb : B<q := by
    have aAbove : q-1<a := by linarith [(abs_lt.mp s.valid).1,s.value]
    dsimp [B]
    linarith
  have ab : (A+B+1)/2=q := by unfold B; ring
  have bLower : q-1<B := by linarith
  have fb : IsFusible B := by
    apply Shape.rounded s.right gb (by linarith)
    · change B-Theorem6.bit d<b
      dsimp [B]
      linarith [s.value,Theorem6.bit_pos d]
    · change b<B+Theorem6.bit d
      dsimp [B]
      linarith [s.value]
  have valid : |A-B|<1 := by rw [abs_lt]; constructor <;> linarith
  exact ⟨A,B,⟨big 0,fb,valid,ab⟩,big,ga,gb⟩

theorem infinite_rank_previous_grid_split {q : ℚ} {d : ℕ}
    (rank : InfiniteLeftRank q) (gq : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d)
    (nt : ¬IsFusible (q-1)) :
    ∃ A B, Split q A B ∧ InfiniteLeftRank A ∧ EnxLimit.Grid A d ∧ EnxLimit.Grid B d :=
  infinite_rank_previous_grid_split_of_rounding infinite_rank_round_up_unconditional rank gq ng nt

theorem ExactOmega.previous_grid_successor_split {q : ℚ} {d : ℕ}
    (rank : ExactOmega q) (gq : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d) :
    ∃ A B, Split q A B ∧ ExactOmega A ∧ IsSucc B ∧
      EnxLimit.Grid A d ∧ EnxLimit.Grid B d := by
  have q2 := infinite_left_rank_ge_two rank.1
  have nt : ¬IsFusible (q-1) := by
    intro ft
    have qgt : 2<q := by
      apply lt_of_le_of_ne q2
      intro e
      exact ng (e ▸ (show EnxLimit.Grid (2:ℚ) d by
        simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)))
    have acc := translate_accumulates ft (by linarith : 1<q-1)
    exact rank.2 (by simpa using acc)
  obtain ⟨A,B,s,ra,ga,gb⟩ := infinite_rank_previous_grid_split rank.1 gq ng nt
  obtain ⟨ea,sb⟩ := rank.split_child_and_successor s ra
  exact ⟨A,B,s,ea,sb,ga,gb⟩

/-- Global strict-window reflection reduces to an earlier-only induction
at exact omega. One may assume a canonical marked trace and a successor
mate, both on the grid of the canonical reference. -/
theorem strict_omega_reflection_iff_previous_grid_splits :
    (∀ x, StrictOmegaPreservedAt x) ↔
    (∀ {x v a b : ℚ} {n d : ℕ}, ExactOmega x → IsFusible v →
      Theorem6.edge v n<x → x<Theorem6.edge v (n+1) →
      (∀ y<x, InfiniteLeftRank y → StrictOmegaPreservedAt y) →
      EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d → Split x a b →
      ExactOmega a → CanonicalOmegaTrace a → IsSucc b →
      EnxLimit.Grid a d → EnxLimit.Grid b d → InfiniteLeftRank (ref x v n)) := by
  classical
  constructor
  · intro all x v a b n d rank fv lo hi
    exact fun _ _ _ _ _ _ _ _ _ => all x v n fv lo hi rank.1
  · intro step
    by_contra fail
    obtain ⟨x,v,n,ex,fv,lo,hi,refFail,early,_⟩ := first_strict_omega_failure_reduction fail
    have x2 := infinite_left_rank_ge_two ex.1
    have miss : ¬IsFusible (x-1) := by
      have loWidth : gapOf v/2^n≤gapOf v :=
        div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
      have hiWidth : 0<gapOf v/2^(n+1) := div_pos (gapOf_pos v) (by positivity)
      change v+gapOf v+1-gapOf v/2^n<x at lo
      change x<v+gapOf v+1-gapOf v/2^(n+1) at hi
      intro f
      exact (succ_eq fv).2 _ f ⟨by linarith,by change x-1<v+gapOf v; linarith⟩
    let exGrid : ∃ d, EnxLimit.Grid x d := ⟨hmax x,Splits.gridF (ex.1 0) le_rfl⟩
    let m := Nat.find exGrid
    have gm : EnxLimit.Grid x m := Nat.find_spec exGrid
    have pos : 0<m := by
      by_contra! h
      have eq : m=0 := by omega
      rw [eq] at gm
      exact miss (half_step_coarse_saturation 0 (gUp (gSub gm (gOne 0)) (by decide)) (by linarith))
    let d := m-1
    have eq : d+1=m := Nat.sub_add_cancel pos
    have g : EnxLimit.Grid x (d+1) := eq.symm ▸ gm
    have ng : ¬EnxLimit.Grid x d := Nat.find_min exGrid (show d<m by omega)
    obtain ⟨a,b,s,ea,sb,ga,gb⟩ := ex.previous_grid_successor_split g ng
    have ac := exact_omega_canonical_trace early ((s.operand (Or.inl rfl)).2) ea
    exact refFail (step ex fv lo hi early g ng s ea ac sb ga gb)

/-- If the successor mate is the first successor of the chart base,
strict-window reflection follows by one earlier marked transport and
fusion with that base. -/
theorem strict_omega_first_successor_mate {q v a : ℚ} {n : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<q) (hi : q<Theorem6.edge v (n+1))
    (earlier : ∀ y<q, InfiniteLeftRank y → StrictOmegaPreservedAt y)
    (s : Split q a (S v)) (ra : InfiniteLeftRank a) :
    InfiniteLeftRank (ref q v n) := by
  have sv : S v=v+gapOf v := rfl
  have refValue (x : ℚ) (j : ℕ) :
      ref x v j=2*x-1-(v+2*gapOf v-gapOf v/2^j) := by
    unfold ref partner
    rw [show S v-v=gapOf v by rw [sv]; ring]
    ring
  cases n with
  | zero =>
    have eq : ref q v 0=a := by
      rw [refValue]
      norm_num
      linarith [s.value]
    exact eq.symm ▸ ra
  | succ n =>
    have half (j : ℕ) : gapOf v/2^(j+1)=(gapOf v/2^j)/2 := by
      rw [pow_succ,div_mul_eq_div_div]
    have al : Theorem6.edge v n<a := by
      change v+gapOf v+1-gapOf v/2^n<a
      change v+gapOf v+1-gapOf v/2^(n+1)<q at lo
      rw [half] at lo
      linarith [s.value]
    have au : a<Theorem6.edge v (n+1) := by
      change a<v+gapOf v+1-gapOf v/2^(n+1)
      change q<v+gapOf v+1-gapOf v/2^((n+1)+1) at hi
      rw [half (n+1)] at hi
      linarith [s.value]
    have ar := earlier a ((s.operand (Or.inl rfl)).2) ra v n fv al au ra
    have legal : |ref a v n-v|<1 := by
      have sg : gapOf v≤1/2 := Splits.inv_pow_le_half (by omega)
      have width : gapOf v/2^n≤gapOf v := div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
      change v+gapOf v+1-gapOf v/2^n<a at al
      change a<v+gapOf v+1-gapOf v/2^(n+1) at au
      rw [half] at au
      rw [refValue,abs_lt]
      constructor <;> linarith
    have val : (ref a v n+v+1)/2=ref q v (n+1) := by
      rw [refValue,refValue,half]
      linarith [s.value]
    exact ar.fuse ⟨ar 0,fv,legal,val⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_previous_grid_split_of_rounding
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_previous_grid_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ExactOmega.previous_grid_successor_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_reflection_iff_previous_grid_splits
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_first_successor_mate
