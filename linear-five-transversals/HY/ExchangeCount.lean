module

public import HY.ExchangeFlip
public import HY.Accounts

@[expose] public section
noncomputable section
namespace HenningYeo
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T U R A B C D e f : Finset α}
  {E : Finset (Finset α)} {x y z u v w p q : α}

def mates (E : Finset (Finset α)) (U : Finset α) (w : α) :=
  U.filter fun x => ∃ A B, Twin E U w A B ∧ x ∈ freeFeeders E U w A ∩ freeFeeders E U w B

theorem mates_eq (d : Twin E U w A B) :
    mates E U w = freeFeeders E U w A ∩ freeFeeders E U w B := by
  ext x
  rw [mates,mem_filter]
  constructor
  · rintro ⟨_,C,D,twin,hx⟩
    obtain ⟨hc,hd⟩ := mem_inter.mp hx
    rcases twin.only d.ha d.a with rfl|rfl <;> rcases twin.only d.hb d.b with rfl|rfl
    all_goals exact mem_inter.mpr ⟨by assumption,by assumption⟩
  · intro hx
    obtain ⟨_,_,_,a,_⟩ := mem_feeders.mp (mem_freeFeeders.mp (mem_inter.mp hx).1).1
    exact ⟨a.1,A,B,d,hx⟩

theorem mates_iff : x ∈ mates E U w ↔ ∃ e u v A B, Cross E U e x w u v A B := by
  constructor
  · intro hx
    obtain ⟨_,A,B,d,hx⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨xa',nod⟩ := mem_freeFeeders.mp ha
    obtain ⟨xa,e,u,a,ue,ua,un⟩ := mem_feeders.mp xa'
    obtain ⟨xb,f,v,b,vf,vb,vn⟩ := mem_feeders.mp (mem_freeFeeders.mp hb).1
    exact ⟨e,u,v,A,B,d,a,nod,xa,xb,ua,vb,ue,(b.unique a) ▸ vf,un,vn⟩
  · rintro ⟨e,u,v,A,B,m⟩
    rw [mates_eq m.twin]
    exact mem_inter.mpr ⟨mem_freeFeeders.mpr
      ⟨mem_feeders.mpr ⟨m.xa,e,u,m.light,m.ue,m.ua,m.un⟩,m.nod⟩,mem_freeFeeders.mpr
      ⟨mem_feeders.mpr ⟨m.xb,e,v,m.light,m.ve,m.vb,m.vn⟩,m.nod⟩⟩

theorem Mark.unique (l : Linear E) (m : Mark E T e x w u v A B)
    (n : Mark E T e x z p q C D) : w = z ∧ residual T u v = residual T p q := by
  have az : z ∈ A := by
    rcases n.d.2.2.2.2.2 u m.a.1 m.d.1 with rfl|rfl
    · exact n.a.unique m.a ▸ n.wa
    exact n.b.unique m.a ▸ n.wb
  have bz : z ∈ B := by
    rcases n.d.2.2.2.2.2 v m.b.1 m.d.2.1 with rfl|rfl
    · exact n.a.unique m.b ▸ n.wa
    exact n.b.unique m.b ▸ n.wb
  have ab : A ≠ B := fun eq => m.d.2.2.1 (m.b.2.2.2.1 _ m.a.1 (eq ▸ m.a.2.2.1))
  refine ⟨Classical.byContradiction fun ne => ab (common_edge_unique l m.a.2.1 m.b.2.1 ne m.wa m.wb az bz),?_⟩
  ext y
  rw [mem_residual,mem_residual]
  constructor
  · rintro ⟨yt,yu,yv⟩
    have ye := (m.res l).avoidsE y (mem_residual.mpr ⟨yt,yu,yv⟩)
    exact ⟨yt,fun eq => ye (eq.symm ▸ n.d.1),fun eq => ye (eq.symm ▸ n.d.2.1)⟩
  rintro ⟨yt,yp,yq⟩
  have ye := (n.res l).avoidsE y (mem_residual.mpr ⟨yt,yp,yq⟩)
  exact ⟨yt,fun eq => ye (eq.symm ▸ m.d.1),fun eq => ye (eq.symm ▸ m.d.2.1)⟩

theorem Cross.pair (l : Linear E) (m : Cross E U e x w u v A B)
    (n : Cross E U e x w p q C D) : u = p ∨ u = q := by
  have ne : A ≠ e := fun eq => m.xa (eq.symm ▸ m.light.2.2.1)
  rcases n.twin.only m.twin.ha m.twin.a with eq|eq
  · exact Or.inl (Classical.byContradiction fun diff => ne (common_edge_unique l m.twin.ha m.light.2.1 diff
      m.ua m.ue (eq.symm ▸ n.ua) n.ue))
  exact Or.inr (Classical.byContradiction fun diff => ne (common_edge_unique l m.twin.ha m.light.2.1 diff
      m.ua m.ue (eq.symm ▸ n.vb) n.ve))

theorem Cross.symm (m : Cross E U e x w u v A B) : Cross E U e x w v u B A :=
  ⟨m.twin.symm,m.light,m.nod,m.xb,m.xa,m.vb,m.ua,m.ve,m.ue,m.vn,m.un⟩

theorem Cross.unique (l : Linear E) (m : Cross E U e x w u v A B)
    (n : Cross E U f x w p q C D) :
    e = f ∧ insert u (insert v (residual U w x)) = insert p (insert q (residual U w x)) := by
  have eq := m.light.unique n.light
  subst f
  refine ⟨rfl,?_⟩
  ext y
  simp only [mem_insert]
  have := m.pair l n
  have := m.symm.pair l n
  have := n.pair l m
  have := n.symm.pair l m
  grind

namespace Prices

def markedEdges (E : Finset (Finset α)) (T : Finset α) := E.filter (Marked E T)
def leftFlags (V : Finset α) (E : Finset (Finset α)) :=
  (minima V E).sigma fun T => (markedEdges E T).sigma fun e => e \ T
def rightFlags (V : Finset α) (E : Finset (Finset α)) :=
  (minima V E).sigma fun U => V.sigma fun w => mates E U w

def Linked (E : Finset (Finset α)) (T e : Finset α) (x : α) (U : Finset α) (w y : α) :=
  x = y ∧ ∃ u v A B, Mark E T e x w u v A B ∧ Cross E U e x w u v A B ∧
    U = insert w (insert x (residual T u v)) ∧ T = insert u (insert v (residual U w x))

theorem flag_bijection (h : Five V E) (l : Linear E) :
    (leftFlags V E).card = (rightFlags V E).card := by
  have fwd : ∀ a ∈ leftFlags V E, ∃ b ∈ rightFlags V E,
      Linked E a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 := by
    rintro ⟨T,e,x⟩ hflag
    obtain ⟨ht,hflag⟩ := mem_sigma.mp hflag
    obtain ⟨he,hx⟩ := mem_sigma.mp hflag
    obtain ⟨he,u,v,A,B,w,d,a,b,wa,wb⟩ := mem_filter.mp he
    have m : Mark E T e x w u v A B :=
      ⟨he,d,a,b,wa,wb,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    obtain ⟨tu,c,back⟩ := m.forward h l (mem_minima.mp ht)
    exact ⟨⟨_,w,x⟩,mem_sigma.mpr ⟨mem_minima.mpr tu,mem_sigma.mpr
      ⟨tu.1 c.twin.a.1,mates_iff.mpr ⟨e,u,v,A,B,c⟩⟩⟩,rfl,u,v,A,B,m,c,rfl,back⟩
  choose g hg link using fwd
  refine card_bij g hg ?_ ?_
  · rintro ⟨T,e,x⟩ ht ⟨S,f,y⟩ hs eq
    have lt := link _ ht
    have ls := link _ hs
    rw [eq] at lt
    obtain ⟨hx,u,v,A,B,_,m,_,back⟩ := lt
    obtain ⟨hy,p,q,C,D,_,n,_,back'⟩ := ls
    have xy : x = y := hx.trans hy.symm
    subst y
    obtain ⟨ef,same⟩ := m.unique l n
    have ts : T = S := back.trans (same.trans back'.symm)
    change e = f at ef
    subst S f
    rfl
  · rintro ⟨U,w,x⟩ hu
    obtain ⟨ht,flag⟩ := mem_sigma.mp hu
    obtain ⟨_,hx⟩ := mem_sigma.mp flag
    obtain ⟨e,u,v,A,B,c⟩ := mates_iff.mp hx
    obtain ⟨tm,m,fwd'⟩ := c.backward h l (mem_minima.mp ht)
    let T := insert u (insert v (residual U w x))
    have marked : Marked E T e := ⟨u,v,A,B,w,m.d,m.a,m.b,m.wa,m.wb⟩
    have left : ⟨T,e,x⟩ ∈ leftFlags V E := mem_sigma.mpr
      ⟨mem_minima.mpr tm,mem_sigma.mpr ⟨mem_filter.mpr ⟨m.he,marked⟩,mem_sdiff.mpr ⟨m.xe,m.xt⟩⟩⟩
    refine ⟨⟨T,e,x⟩,left,?_⟩
    have ll := link _ left
    generalize g _ left = k at ll ⊢
    obtain ⟨S,z,y⟩ := k
    obtain ⟨xy,p,q,C,D,n,_,hs,_⟩ := ll
    obtain ⟨wz,eq⟩ := m.unique l n
    change x = y at xy
    change w = z at wz
    subst y z
    have su : S = U := hs.trans ((congrArg (fun R => insert w (insert x R)) eq.symm).trans fwd'.symm)
    subst S
    rfl

theorem exchange_count (h : Five V E) (l : Linear E) :
    (∑ U ∈ minima V E, ∑ w ∈ V, (mates E U w).card) =
      ∑ T ∈ minima V E, 3 * (markedEdges E T).card := by
  have eq := flag_bijection h l
  simp only [leftFlags,rightFlags,card_sigma] at eq
  rw [← eq]
  refine sum_congr rfl fun T ht => ?_
  have three : ∀ e ∈ markedEdges E T, (e \ T).card = 3 := by
    intro e he
    obtain ⟨he,u,v,A,B,z,d,a,b,_,_⟩ := mem_filter.mp he
    have pair : e ∩ T = {u,v} := by
      ext q
      rw [mem_inter,mem_insert,mem_singleton]
      constructor
      · exact fun p => d.2.2.2.2.2 _ p.2 p.1
      rintro (rfl|rfl)
      · exact ⟨d.1,a.1⟩
      exact ⟨d.2.1,b.1⟩
    have := card_sdiff_add_card_inter e T
    rw [pair,card_pair d.2.2.1,(h e he).2] at this
    omega
  rw [sum_congr rfl three]
  simp [Nat.mul_comm]

end Prices
end HenningYeo
