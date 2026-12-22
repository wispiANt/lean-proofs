module

public import EH26.ProductGame

/-! One calendar for finitely many copies. A stage may be split
into m substages. Substages run downwards. Within a substage every copy
has one time for each possible node. -/

@[expose] public section
namespace EH26.Flat82
open EH26.Geo.Words.Game
open EH25.Opt (Code cap)

/-- The same letters and signs with other cuts. -/
def fine (a : Code) (f : Nat → Nat) : Code := ⟨a.last,f,a.sign⟩

namespace Calendar82
variable (k c m : Nat) (A : Nat → Code) (F : Nat → Nat → Nat)

def width := cap k*c
def sub (t : Nat) := k*m-1-t/width k c
def own (t : Nat) := (t/cap k)%c
def node (t : Nat) := t%cap k
def stop := (k*m-1)*width k c

def Live (r t x : Nat) : Prop :=
  t < stop k c m ∧ own k c t = r ∧ (fine (A r) (F r)).block (sub k c m t) x = node k t ∧
    ∃ y ≤ (A r).last, (fine (A r) (F r)).block (sub k c m t) y = node k t ∧
      (fine (A r) (F r)).block (sub k c m t-1) y ≠ (fine (A r) (F r)).block (sub k c m t-1) x

noncomputable def tree (r : Nat) : Tree := fun t x => by
  classical
  exact if Live k c m A F r t x then (fine (A r) (F r)).block (sub k c m t-1) x+1 else 0

variable {k c m A F} {r s t x y j : Nat}

private theorem coarser {a : Code} {l n : Nat} (hl : l ≤ n) (e : a.block l x = a.block l y) :
    a.block n x = a.block n y := by
  rcases Nat.le_total x y with xy|yx
  · exact (a.same_block xy _).mpr (Nat.le_trans ((a.same_block xy _).mp e) hl)
  exact ((a.same_block yx _).mpr (Nat.le_trans ((a.same_block yx _).mp e.symm) hl)).symm

private theorem block_mono (a : Code) (l : Nat) {i j : Nat} (h : i ≤ j) :
    a.block l i ≤ a.block l j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := a.block_le l j
    rw [Code.block]
    split <;> omega

theorem tree_pos : 0 < tree k c m A F r t x ↔ Live k c m A F r t x := by
  unfold tree; split <;> simp_all

theorem tree_live (h : Live k c m A F r t x) :
    tree k c m A F r t x = (fine (A r) (F r)).block (sub k c m t-1) x+1 := by
  unfold tree; rw [if_pos h]

theorem transfer (h : Live k c m A F r t x) (hx : x ≤ (A r).last)
    (e : (fine (A r) (F r)).block (sub k c m t) x = (fine (A r) (F r)).block (sub k c m t) y) :
    Live k c m A F r t y := by
  obtain ⟨a,b,n,z,hz,ez,dz⟩ := h
  refine ⟨a,b,e.symm.trans n,?_⟩
  by_cases q : (fine (A r) (F r)).block (sub k c m t-1) z =
      (fine (A r) (F r)).block (sub k c m t-1) y
  · exact ⟨x,hx,n,fun u => dz (q.trans u.symm)⟩
  · exact ⟨z,hz,ez,q⟩

theorem sub_mono (h : s ≤ t) : sub k c m t ≤ sub k c m s := by
  have := Nat.div_le_div_right (c:=width k c) h
  unfold sub; omega

theorem sub_pos (h : t < stop k c m) : 1 ≤ sub k c m t :=
  Nat.sub_pos_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))

theorem same_time (h : sub k c m s = sub k c m t) (hs : s < stop k c m) (ht : t < stop k c m)
    (o : own k c s = own k c t) (n : node k s = node k t) : s = t := by
  have ps : s/width k c < k*m-1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs)
  have pt : t/width k c < k*m-1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  unfold sub at h
  have e : s/width k c = t/width k c := by omega
  unfold width at e
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at e
  have a := Nat.div_add_mod (s/cap k) c
  have b := Nat.div_add_mod (t/cap k) c
  unfold own at o
  rw [e,o,b] at a
  have u := Nat.div_add_mod s (cap k)
  have v := Nat.div_add_mod t (cap k)
  unfold node at n
  rw [n,← a,v] at u
  exact u.symm

/-- The time at which copy r plays node b of substage j. -/
theorem time (hr : r < c) (j1 : 1 ≤ j) (jk : j < k*m) {b : Nat} (hb : b < cap k) :
    ∃ t < stop k c m, sub k c m t = j ∧ own k c t = r ∧ node k t = b := by
  have H : 0 < cap k := by omega
  have small : r*cap k+b < width k c := by
    have := Nat.mul_le_mul_right (cap k) (show r+1 ≤ c from hr)
    rw [Nat.succ_mul,Nat.mul_comm c] at this
    unfold width; omega
  have W : 0 < width k c := by omega
  refine ⟨(k*m-1-j)*width k c+(r*cap k+b),?_,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right (width k c) (show k*m-1-j+1 ≤ k*m-1 by omega)
    rw [Nat.succ_mul] at this
    unfold stop; omega
  · unfold sub
    rw [Nat.mul_comm (k*m-1-j),Nat.mul_add_div W,Nat.div_eq_of_lt small]
    omega
  · unfold own
    have e : (k*m-1-j)*width k c+(r*cap k+b) = cap k*(c*(k*m-1-j)+r)+b := by
      unfold width; grind
    rw [e,Nat.mul_add_div H,Nat.div_eq_of_lt hb,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  · unfold node
    have e : (k*m-1-j)*width k c+(r*cap k+b) = cap k*(c*(k*m-1-j)+r)+b := by
      unfold width; grind
    rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]

theorem agree (hx : x ≤ (A r).last) (hy : y ≤ (A r).last)
    (e : (fine (A r) (F r)).block j x = (fine (A r) (F r)).block j y) (lt : j < sub k c m t) :
    tree k c m A F r t x = tree k c m A F r t y := by
  have q := coarser (Nat.le_of_lt lt) e
  have p := coarser (show j ≤ sub k c m t-1 by omega) e
  have l : Live k c m A F r t x ↔ Live k c m A F r t y :=
    ⟨fun h => transfer h hx q,fun h => transfer h hy q.symm⟩
  by_cases u : Live k c m A F r t x
  · rw [tree_live u,tree_live (l.mp u),p]
  · have a := mt tree_pos.mp u
    have b := mt tree_pos.mp (mt l.mpr u)
    omega

/-- The conditions on the substages of one copy. -/
structure Split (k m : Nat) (a : Code) (f : Nat → Nat) : Prop where
  legal : a.Legal k (cap k)
  cut : ∀ i < a.last, f i/m = a.cut i

variable (hm : 0 < m)
include hm

theorem coarse {a : Code} {f : Nat → Nat} (h : Split k m a f) (xy : x ≤ y) (hy : y ≤ a.last) (j : Nat) :
    a.block j x = a.block j y ↔ (fine a f).edge x y < (j+1)*m := by
  rw [a.same_block xy,a.edge_le xy]
  have pos : 0 < (j+1)*m := Nat.mul_pos (Nat.succ_pos j) hm
  have e := (fine a f).edge_le xy ((j+1)*m-1)
  rw [show (fine a f).edge x y < (j+1)*m ↔ (fine a f).edge x y ≤ (j+1)*m-1 by omega,e]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun iy => ?_
  rw [← h.cut i (by omega),← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm]
  change f i < (j+1)*m ↔ f i ≤ (j+1)*m-1
  omega

theorem edge_bounds {a : Code} {f : Nat → Nat} (h : Split k m a f) (xy : x < y) (hy : y ≤ a.last) :
    m ≤ (fine a f).edge x y ∧ (fine a f).edge x y < k*m := by
  have r := a.edge_range h.legal xy hy
  have lo := not_congr (coarse hm h (Nat.le_of_lt xy) hy 0)
  have hi := coarse hm h (Nat.le_of_lt xy) hy (k-1)
  rw [a.same_block (Nat.le_of_lt xy)] at lo hi
  rw [show k-1+1 = k by omega] at hi
  exact ⟨by have := lo.mp (by omega); omega,hi.mp (by omega)⟩

/-- Two leaves are separated at a time in the substage of their edge. -/
theorem meet (hr : r < c) (h : Split k m (A r) (F r)) (xy : x < y) (hy : y ≤ (A r).last) :
    ∃ t < stop k c m, sub k c m t = (fine (A r) (F r)).edge x y ∧
      0 < tree k c m A F r t x ∧ tree k c m A F r t x < tree k c m A F r t y := by
  obtain ⟨lo,hi⟩ := edge_bounds hm h xy hy
  have b := (fine (A r) (F r)).block_le ((fine (A r) (F r)).edge x y) x
  obtain ⟨t,ht,ej,eo,en⟩ := time (m:=m) hr (Nat.le_trans hm lo) hi
    (show (fine (A r) (F r)).block ((fine (A r) (F r)).edge x y) x < cap k by
      have := h.legal.1; omega)
  obtain ⟨e,ne⟩ := ((fine (A r) (F r)).first_separation (Nat.le_of_lt xy) _
    (Nat.le_trans hm lo)).mp rfl
  rw [← ej] at e en ne
  have lx : Live k c m A F r t x := ⟨ht,eo,en.symm,y,hy,e.symm.trans en.symm,Ne.symm ne⟩
  have ly : Live k c m A F r t y := transfer lx (by omega) e
  have mo := block_mono (fine (A r) (F r)) (sub k c m t-1) (Nat.le_of_lt xy)
  refine ⟨t,ht,ej,tree_pos.mpr lx,?_⟩
  rw [tree_live lx,tree_live ly]
  omega

omit hm in
/-- A separation takes place in the substage of the edge. -/
theorem substage (xy : x < y) (p : 0 < tree k c m A F r t x)
    (q : tree k c m A F r t x < tree k c m A F r t y) :
    sub k c m t = (fine (A r) (F r)).edge x y ∧
      tree k c m A F r t x = (fine (A r) (F r)).block ((fine (A r) (F r)).edge x y-1) x+1 ∧
      tree k c m A F r t y = (fine (A r) (F r)).block ((fine (A r) (F r)).edge x y-1) y+1 := by
  have lx := tree_pos.mp p
  have ly := tree_pos.mp (show 0 < tree k c m A F r t y by omega)
  rw [tree_live lx,tree_live ly] at q
  have j1 : 1 ≤ sub k c m t := sub_pos lx.1
  have e := ((fine (A r) (F r)).first_separation (Nat.le_of_lt xy) _ j1).mpr
    ⟨lx.2.2.1.trans ly.2.2.1.symm,Nat.ne_of_lt (Nat.lt_of_succ_lt_succ q)⟩
  rw [e]
  exact ⟨rfl,tree_live lx,tree_live ly⟩

theorem refinement (hr : r < c) (h : Split k m (A r) (F r)) :
    Refinement k (stop k c m) (fun t => sub k c m t/m) (A r) (tree k c m A F r) where
  legal := h.legal
  finite t x hx p := by
    obtain ⟨ht,_,ex,z,hz,ez,dz⟩ := tree_pos.mp p
    have j1 : 1 ≤ sub k c m t := sub_pos ht
    have bounds : m ≤ sub k c m t ∧ sub k c m t < k*m := by
      rcases Nat.lt_trichotomy x z with l|l|l
      · rw [← ((fine (A r) (F r)).first_separation (Nat.le_of_lt l) _ j1).mpr
          ⟨ex.trans ez.symm,Ne.symm dz⟩]
        exact edge_bounds hm h l hz
      · exact absurd (by rw [l]) dz
      · rw [← ((fine (A r) (F r)).first_separation (Nat.le_of_lt l) _ j1).mpr
          ⟨ez.trans ex.symm,dz⟩]
        exact edge_bounds hm h l hx
    exact ⟨ht,Nat.div_pos bounds.1 hm,(Nat.div_lt_iff_lt_mul hm).mpr bounds.2⟩
  active t x y hx hy p := by
    have lx := tree_pos.mp p
    constructor
    · intro q s st
      have ly := tree_pos.mp q
      have e := lx.2.2.1.trans ly.2.2.1.symm
      rcases Nat.eq_or_lt_of_le (sub_mono (k:=k) (c:=c) (m:=m) (Nat.le_of_lt st)) with eq|lt
      · have no (z : Nat) (hz : (fine (A r) (F r)).block (sub k c m t) z = node k t) :
            ¬Live k c m A F r s z := by
          rintro ⟨hs,o,n,_⟩
          rw [← eq,hz] at n
          have := same_time eq.symm hs lx.1 (o.trans lx.2.1.symm) n.symm
          omega
        have zx := mt tree_pos.mp (no x lx.2.2.1)
        have zy := mt tree_pos.mp (no y ly.2.2.1)
        omega
      · exact agree hx hy e lt
    · intro past
      refine tree_pos.mpr (transfer lx hx ?_)
      apply Classical.byContradiction
      intro ne
      have key {u v : Nat} (uv : u < v) (hv : v ≤ (A r).last)
          (d : (fine (A r) (F r)).block (sub k c m t) u ≠ (fine (A r) (F r)).block (sub k c m t) v)
          (sp : SamePast (tree k c m A F r) t u v) : False := by
        rw [Ne,(fine (A r) (F r)).same_block (Nat.le_of_lt uv)] at d
        obtain ⟨s,_,es,_,ds⟩ := meet hm hr h uv hv
        have := sp s (Nat.lt_of_not_ge fun ts => by
          have := sub_mono (k:=k) (c:=c) (m:=m) ts; omega)
        omega
      rcases Nat.lt_trichotomy x y with l|l|l
      · exact key l hy ne past
      · exact ne (by rw [l])
      · exact key l hx (Ne.symm ne) fun s hs => (past s hs).symm
  order t x y xy hy p q := by
    rw [tree_live (tree_pos.mp p),tree_live (tree_pos.mp q)]
    exact Nat.succ_le_succ (block_mono _ _ (Nat.le_of_lt xy))
  splits t x hx p := by
    have lx := tree_pos.mp p
    obtain ⟨z,hz,ez,dz⟩ := lx.2.2.2
    have lz := transfer lx hx (lx.2.2.1.trans ez.symm)
    refine ⟨z,hz,tree_pos.mpr lz,?_⟩
    rw [tree_live lx,tree_live lz]
    omega
  partition x y xy hy j := by
    rw [coarse hm h xy hy j]
    constructor
    · intro lt t jt
      have := (Nat.le_div_iff_mul_le hm).mp (show j+1 ≤ sub k c m t/m from jt)
      exact agree (by omega) hy (((fine (A r) (F r)).same_block xy _).mpr (Nat.le_refl _)) (by omega)
    · intro all
      apply Classical.byContradiction
      intro no
      have l : x < y := by
        rcases Nat.eq_or_lt_of_le xy with rfl|l
        · rw [Code.edge_diag] at no
          have : 0 < (j+1)*m := Nat.mul_pos (Nat.succ_pos j) hm
          omega
        · exact l
      obtain ⟨t,_,et,_,d⟩ := meet hm hr h l hy
      have := all t (by
        change j+1 ≤ _
        rw [Nat.le_div_iff_mul_le hm,et]; omega)
      omega

noncomputable def arena (h : ∀ r < c, Split k m (A r) (F r)) : Arena k c A where
  stop := stop k c m
  level t := sub k c m t/m
  tree := tree k c m A F
  order _ _ st _ := Nat.div_le_div_right (sub_mono st)
  refine r hr := refinement hm hr (h r hr)
  owner _ _ _ _ _ _ _ _ _ p q := (tree_pos.mp p).2.1.symm.trans (tree_pos.mp q).2.1

end Calendar82
end EH26.Flat82
