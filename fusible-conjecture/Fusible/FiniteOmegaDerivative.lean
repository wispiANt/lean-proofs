module

public import Fusible.AccumulationReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- The finite left derivatives of the infinite-left-rank set.
Index zero is infinite left rank, rather than the fusible set itself. -/
def OmegaDerivative : ℕ → ℚ → Prop
  | 0, x => InfiniteLeftRank x
  | k+1, x => IsFusible x ∧ ∀ t<x, ∃ y, t<y ∧ y<x ∧ OmegaDerivative k y

theorem OmegaDerivative.fusible {k : ℕ} {x : ℚ} (rank : OmegaDerivative k x) :
    IsFusible x := by
  cases k with
  | zero => exact rank 0
  | succ k => exact rank.1

/-- The points (1,S(1),S^2(1),\ldots) are the bases for the finite
derivatives above omega. -/
def omegaSeedBase : ℕ → ℚ
  | 0 => 1
  | k+1 => S (omegaSeedBase k)

theorem omegaSeedBase_fusible (k : ℕ) : IsFusible (omegaSeedBase k) := by
  induction k with
  | zero => exact R2.one_fus
  | succ k ih => exact (succ_eq ih).1

theorem omegaSeedBase_height (k : ℕ) : hmax (omegaSeedBase k)=k+2 := by
  induction k with
  | zero => exact R2.hmax_one_eq
  | succ k ih =>
    unfold omegaSeedBase
    have ht : hmax (S (omegaSeedBase k))=hmax (omegaSeedBase k)+1 :=
      hmax_succ (omegaSeedBase_fusible k)
    rw [ht,ih]

theorem omegaSeedBase_value (k : ℕ) : omegaSeedBase k=5/4-bit (k+2) := by
  induction k with
  | zero => norm_num [omegaSeedBase,bit]
  | succ k ih =>
    change S (omegaSeedBase k)=5/4-bit (k+1+2)
    have eq : gapOf (omegaSeedBase k)=bit (k+1+2) := by
      unfold gapOf bit
      rw [omegaSeedBase_height,show k+2+1=k+1+2 by omega]
    change omegaSeedBase k+gapOf (omegaSeedBase k)=_
    rw [eq,ih,show k+1+2=k+2+1 by omega,Theorem6.bit_succ (k+2)]
    ring

theorem omegaSeedBase_one_le (k : ℕ) : 1≤omegaSeedBase k := by
  rw [omegaSeedBase_value]
  have half := Theorem6.bit_le (show 2≤k+2 by omega)
  norm_num [bit] at half ⊢
  linarith

theorem omega_fuse_left_approximation {x a b : ℚ} (sp : Split x a b) {t : ℚ} (tx : t<x)
    {p : ℚ → Prop} (near : ∀ u<a, ∃ z, u<z ∧ z<a ∧ IsFusible z ∧ p z) :
    ∃ z y, t<y ∧ y<x ∧ Split y z b ∧ p z := by
  have legal := abs_lt.mp sp.valid
  let cutoff := max (b-1) (2*t-b-1)
  obtain ⟨z,gl,gh,fz,pz⟩ := near cutoff (max_lt (by linarith) (by linarith [sp.value]))
  have l := (le_max_left (b-1) (2*t-b-1)).trans_lt gl
  have h := (le_max_right (b-1) (2*t-b-1)).trans_lt gl
  have ok : |z-b|<1 := by rw [abs_lt]; constructor <;> linarith
  exact ⟨z,(z+b+1)/2,by linarith,by linarith [sp.value],⟨fz,sp.right,ok,rfl⟩,pz⟩

theorem OmegaDerivative.fuse {k : ℕ} {x a b : ℚ} (rank : OmegaDerivative k a)
    (sp : Split x a b) : OmegaDerivative k x := by
  induction k generalizing x a b with
  | zero => exact InfiniteLeftRank.fuse rank sp
  | succ k rec =>
    refine ⟨(Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).1,?_⟩
    intro t tx
    have near (u : ℚ) (ua : u<a) : ∃ z, u<z ∧ z<a ∧ IsFusible z ∧ OmegaDerivative k z := by
      obtain ⟨z,lo,hi,rz⟩ := rank.2 u ua
      exact ⟨z,lo,hi,rz.fusible,rz⟩
    obtain ⟨z,y,lo,hi,sy,rz⟩ := omega_fuse_left_approximation sp tx near
    exact ⟨y,lo,hi,rec rz sy⟩

/-- A varying ordinary limit arm raises the finite derivative of the
fixed other arm by one. -/
theorem OmegaDerivative.fuse_limit {k : ℕ} {x a b : ℚ} (rank : OmegaDerivative k b)
    (sp : Split x a b) (lim : Limit a) : OmegaDerivative (k+1) x := by
  refine ⟨(Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).1,?_⟩
  intro t tx
  have near (u : ℚ) (ua : u<a) : ∃ z, u<z ∧ z<a ∧ IsFusible z ∧ True := by
    obtain ⟨z,lo,hi,fz⟩ := (Limit.hasLeftRank lim).2 u ua
    exact ⟨z,lo,hi,fz,trivial⟩
  obtain ⟨z,y,lo,hi,sy,_⟩ := omega_fuse_left_approximation sp tx near
  exact ⟨y,lo,hi,rank.fuse sy.swap⟩

theorem omega_translate_as_limit_fusion {p : ℚ} (fp : IsFusible p) :
    Split (S p+1) (Z p) (p+1) ∧ Limit (Z p) := by
  have fl := SE1.runlim_ns fp
  have small : gapOf p≤1/2 := Splits.inv_pow_le_half (by omega)
  have lg : |Z p-(p+1)|<1 := by rw [abs_lt]; unfold Z; constructor <;> linarith [gapOf_pos p]
  exact ⟨⟨fl.1,add_one fp,lg,by unfold Z; change _=p+gapOf p+1; linarith⟩,fl⟩

/-- Every occupied base at or above the kth seed has a translate in
the kth finite derivative. -/
theorem omegaDerivative_translate (k : ℕ) {v : ℚ} (fv : IsFusible v)
    (base : omegaSeedBase k≤v) : OmegaDerivative k (v+1) := by
  induction k generalizing v with
  | zero =>
    exact infinite_left_rank_iff_translate_or_split.mpr
      (Or.inl ⟨by change 1≤v at base; linarith,by simpa using fv⟩)
  | succ k rec =>
    have vAbove : omegaSeedBase k<v := (lt_add_of_pos_right _ (gapOf_pos (omegaSeedBase k))).trans_le base
    by_cases sv : IsSucc v
    · obtain ⟨p,fp,e⟩ := sv
      have seed : omegaSeedBase k≤p := by
        by_contra! small
        have impossible : S p≤omegaSeedBase k := by
          by_contra! lt
          exact (succ_eq fp).2 _ (omegaSeedBase_fusible k) ⟨small,lt⟩
        exact (not_le_of_gt vAbove) (e.symm ▸ impossible)
      have sp := omega_translate_as_limit_fusion fp
      rw [e]
      exact (rec fp seed).fuse_limit sp.1 sp.2
    · refine ⟨add_one fv,?_⟩
      have lv : Limit v := ⟨fv,by linarith [omegaSeedBase_one_le k],sv⟩
      intro t tv
      obtain ⟨p,lp,hp,fp⟩ := (Limit.hasLeftRank lv).2 (max (omegaSeedBase k) (t-1))
        (max_lt vAbove (by linarith))
      have seed := (le_max_left (omegaSeedBase k) (t-1)).trans_lt lp
      have tp := (le_max_right (omegaSeedBase k) (t-1)).trans_lt lp
      exact ⟨p+1,by linarith,by linarith,rec fp seed.le⟩

theorem omega_bottom_translate_split {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    Split (Theorem6.edge v (n+1)) (v+1) (Splits.sj v (n+1)) := by
  have eq : bit (hmax v+(n+1))=2*bit (hmax v+1+(n+1)) := by
    rw [show hmax v+1+(n+1)=hmax v+(n+1)+1 by omega,Theorem6.bit_succ]
    ring
  have value : ((v+1)+Splits.sj v (n+1)+1)/2=Theorem6.edge v (n+1) := by
    rw [Theorem6.edge_eq,Theorem6.sj_bit,eq]
    unfold Theorem6.Z gapOf bit
    ring
  have legal : |(v+1)-Splits.sj v (n+1)|<1 := by
    rw [Theorem6.sj_bit,abs_lt]
    unfold Theorem6.Z
    have cap : bit (hmax v+(n+1))<2*gapOf v :=
      (Theorem6.bit_lt (by omega)).trans_eq (Splits.two_gap v).symm
    have small : gapOf v≤1/2 := Splits.inv_pow_le_half (by omega)
    constructor <;> linarith [bit_pos (hmax v+(n+1))]
  exact ⟨add_one fv,(Splits.sj_fus fv _).1,legal,value⟩

/-- A base at or above the kth seed gives the kth derivative at every
bottom in its sequence. -/
theorem omegaDerivative_bottom (k n : ℕ) {v : ℚ} (fv : IsFusible v)
    (base : omegaSeedBase k≤v) : OmegaDerivative k (Theorem6.edge v n) := by
  have tr := omegaDerivative_translate k fv base
  cases n with
  | zero => simpa only [Theorem6.edge_zero] using tr
  | succ n => exact tr.fuse (omega_bottom_translate_split fv n)

/-- A base strictly beyond the kth seed already gives derivative k+1
at every bottom. -/
theorem omegaDerivative_bottom_above (k n : ℕ) {v : ℚ} (fv : IsFusible v)
    (above : omegaSeedBase k<v) : OmegaDerivative (k+1) (Theorem6.edge v n) := by
  apply omegaDerivative_bottom (k+1) n fv
  by_contra! lt
  exact (succ_eq (omegaSeedBase_fusible k)).2 v fv ⟨above,lt⟩


theorem OmegaDerivative.infinite {k : ℕ} {x : ℚ} (rank : OmegaDerivative k x) :
    InfiniteLeftRank x := by
  induction k generalizing x with
  | zero => exact rank
  | succ k rec =>
    intro i
    cases i with
    | zero => exact rank.1
    | succ i =>
      refine ⟨rank.1,?_⟩
      intro t tx
      obtain ⟨y,lo,hi,ry⟩ := rank.2 t tx
      exact ⟨y,lo,hi,rec ry i⟩

private theorem omega_reference_affine (v x y : ℚ) (n : ℕ) :
    ref y v n=ref x v n+2*(y-x) := by unfold ref partner; ring

/-- Every finite derivative transports through a strict window under
smaller Good. Pullback uses only the inverse window. -/
theorem omegaDerivative_window_iff {P v x : ℚ} {n : ℕ} (k : ℕ) (ih : IH P)
    (fv : IsFusible v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (xp : x≤P) : OmegaDerivative k x ↔ OmegaDerivative k (ref x v n) := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun rank i => rank_push_reference fv ih i lo hi xp (rank i),
      fun rank i => rank_pull_reference fv i lo hi (rank i)⟩
  | succ k rec =>
    constructor
    · intro rank
      have occ : IsFusible (ref x v n) := rank_push_reference fv ih 0 lo hi xp rank.fusible
      refine ⟨occ,?_⟩
      intro t tr
      let cut := max (Theorem6.edge v n) (x+(t-ref x v n)/2)
      have cx : cut<x := max_lt lo (by linarith)
      obtain ⟨y,yl,yh,ry⟩ := rank.2 cut cx
      have wy := (le_max_left (Theorem6.edge v n) (x+(t-ref x v n)/2)).trans_lt yl
      have sy := (le_max_right (Theorem6.edge v n) (x+(t-ref x v n)/2)).trans_lt yl
      have eq := omega_reference_affine v x y n
      exact ⟨ref y v n,by linarith,by linarith,(rec wy (yh.trans hi) (yh.le.trans xp)).mp ry⟩
    · intro rank
      refine ⟨Theorem6.inverse_window fv lo.le hi rank.fusible,?_⟩
      intro t tx
      let cutoff := max t (Theorem6.edge v n)
      have aff := omega_reference_affine v x cutoff n
      have cu : cutoff<x := max_lt tx lo
      obtain ⟨y,yl,yh,ry⟩ := rank.2 (ref cutoff v n) (by linarith)
      let z := x+(y-ref x v n)/2
      have eq : ref z v n=y := by rw [omega_reference_affine v x z n]; dsimp [z]; ring
      have cz : cutoff<z := by dsimp [z]; linarith
      have zx : z<x := by dsimp [z]; linarith
      have zl := (le_max_right t (Theorem6.edge v n)).trans_lt cz
      exact ⟨z,(le_max_left t (Theorem6.edge v n)).trans_lt cz,zx,
        (rec zl (zx.trans hi) (zx.le.trans xp)).mpr (eq.symm ▸ ry)⟩

private theorem omegaDerivative_ge_two {k : ℕ} {x : ℚ} (rank : OmegaDerivative k x) : 2≤x := by
  induction k generalizing x with
  | zero => exact infinite_left_rank_ge_two rank
  | succ k rec =>
    obtain ⟨y,_,yx,ry⟩ := rank.2 (x-1) (by linarith)
    exact (rec ry).trans yx.le

private theorem omegaDerivative_succ_gt_two {k : ℕ} {x : ℚ}
    (rank : OmegaDerivative (k+1) x) : 2<x := by
  obtain ⟨y,_,yx,ry⟩ := rank.2 (x-1) (by linarith)
  exact (omegaDerivative_ge_two ry).trans_lt yx

/-- The first point in derivative k is precisely one plus the kth seed
base. No point below it has that derivative. -/
theorem omegaDerivative_first (k : ℕ) {x : ℚ} (rank : OmegaDerivative k x) :
    omegaSeedBase k+1≤x := by
  induction k generalizing x with
  | zero =>
    change (1:ℚ)+1≤x
    linarith [infinite_left_rank_ge_two rank]
  | succ k rec =>
    by_contra! small
    have x2 := omegaDerivative_succ_gt_two rank
    let v := omegaSeedBase k
    have fv : IsFusible v := omegaSeedBase_fusible k
    have left : v+1<x := by
      obtain ⟨y,_,yx,ry⟩ := rank.2 (x-1) (by linarith)
      exact (rec ry).trans_lt yx
    have bs : base x=v := by
      have spec := base_spec (by linarith : 1≤x)
      apply le_antisymm _ (spec.2.2 v fv (by linarith))
      by_contra! gt
      exact (succ_eq fv).2 _ spec.1 ⟨gt,by change base x<omegaSeedBase (k+1); linarith [spec.2.1]⟩
    have iv : InIv v (S v) x (idx x) := by
      simpa only [bs] using strip_spec (by linarith : 1≤x)
    have low : Theorem6.edge v (idx x)≤x := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
    have high : x<Theorem6.edge v (idx x+1) := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
    have window : ∃ n, Theorem6.edge v n<x ∧ x≤Theorem6.edge v (n+1) := by
      rcases low.eq_or_lt with atEdge|interior
      · cases i : idx x with
        | zero =>
          rw [i,Theorem6.edge_zero] at atEdge
          exact ((ne_of_lt left) atEdge).elim
        | succ n =>
          rw [i] at atEdge
          exact ⟨n,atEdge ▸ Theorem6.edge_strict v (Nat.lt_succ_self n),atEdge.ge⟩
      · exact ⟨idx x,interior,high.le⟩
    obtain ⟨n,lo,hi⟩ := window
    obtain ⟨y,yl,yx,ry⟩ := rank.2 _ lo
    have y3 : y<3 := by
      have b := omegaSeedBase_value (k+1)
      linarith [bit_pos (k+1+2)]
    have rr := (omegaDerivative_window_iff k
      (fun t ft tp => good_first_band ⟨t,ft⟩ (by linarith)) fv yl (yx.trans_le hi)
      (show y≤(3:ℚ) from y3.le)).mp ry
    have geom := interior_deficit_geometry yl (yx.trans_le hi)
    linarith [rec rr,geom.1]

/-- Exact finite derivative k means membership at k and failure of
membership at the next finite derivative. -/
def ExactOmegaDerivative (k : ℕ) (x : ℚ) : Prop :=
  OmegaDerivative k x ∧ ¬OmegaDerivative (k+1) x

/-- Left derivative at a bottom is determined by how its base compares
with the corresponding seed. -/
theorem omegaDerivative_bottom_iff (k n : ℕ) {v : ℚ} (fv : IsFusible v) :
    OmegaDerivative k (Theorem6.edge v n) ↔ omegaSeedBase k≤v := by
  constructor
  · intro rank
    by_contra! less
    have sv : S v≤omegaSeedBase k := by
      by_contra! bad
      exact (succ_eq fv).2 _ (omegaSeedBase_fusible k) ⟨less,bad⟩
    have upper : Theorem6.edge v n<S v+1 := by
      change v+gapOf v+1-gapOf v/2^n<v+gapOf v+1
      exact sub_lt_self _ (div_pos (gapOf_pos v) (by positivity))
    linarith [omegaDerivative_first k rank]
  · exact omegaDerivative_bottom k n fv

/-- The kth seed produces exactly the kth derivative at each of its
window bottoms, and it is the only base that can do so. -/
theorem exact_omegaDerivative_bottom_iff (k n : ℕ) {v : ℚ} (fv : IsFusible v) :
    ExactOmegaDerivative k (Theorem6.edge v n) ↔ v=omegaSeedBase k := by
  constructor
  · intro ex
    apply le_antisymm _ ((omegaDerivative_bottom_iff k n fv).mp ex.1)
    by_contra! more
    exact ex.2 (omegaDerivative_bottom_above k n fv more)
  · rintro rfl
    refine ⟨omegaDerivative_bottom k n fv le_rfl,?_⟩
    intro bad
    have impossible := (omegaDerivative_bottom_iff (k+1) n fv).mp bad
    change omegaSeedBase k+gapOf (omegaSeedBase k)≤omegaSeedBase k at impossible
    linarith [gapOf_pos (omegaSeedBase k)]

/-- A bottom belongs to every finite derivative exactly when its base
is at least 5/4, the supremum of the finite seed bases. -/
theorem all_finite_omegaDerivatives_at_bottom_iff (n : ℕ) {v : ℚ} (fv : IsFusible v) :
    (∀ k, OmegaDerivative k (Theorem6.edge v n)) ↔ 5/4≤v := by
  constructor
  · intro all
    by_contra! small
    have pos : 0<(5/4:ℚ)-v := sub_pos.mpr small
    obtain ⟨m,lt⟩ := exists_pow_lt_of_lt_one pos (show (1/2:ℚ)<1 by norm_num)
    have e : bit m<5/4-v := by simpa only [one_div_pow,bit] using lt
    have s := (omegaDerivative_bottom_iff m n fv).mp (all m)
    rw [omegaSeedBase_value] at s
    have cap := Theorem6.bit_le (show m≤m+2 by omega)
    linarith
  · intro above k
    apply omegaDerivative_bottom k n fv
    rw [omegaSeedBase_value]
    linarith [bit_pos (k+2)]

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omegaDerivative_bottom_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omegaDerivative_window_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omegaDerivative_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omegaDerivative_bottom_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.all_finite_omegaDerivatives_at_bottom_iff
