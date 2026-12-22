module

public import KochNarayan.Rigidity

@[expose] public section

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V) (c : Bool)

def score := F (M.a c) (M.a (!c)) (M.r c) (M.r (!c))

/-- Intrinsic description up to relabeling. All extra vertices on the c side
are common neighbors if there is more than one center there. In that case
the opposite pools have no excess either. Each private block deletes precisely
the row of the designated pendant, consistently across the opposite side. -/
def standard :=
  M.X (!c) = ∅ ∧ (M.a c = 1 ∨ (M.alpha c = 0 ∧ M.r (!c) = 0)) ∧
  (∀ x ∈ M.X c, M.I x = M.A c ∧ ∀ j ∈ M.A (!c), M.full x j) ∧
  (∀ i ∈ M.A c, ∀ j ∈ M.A (!c), ¬M.G i j) ∧
  (∀ i ∈ M.A c, M.uniform c i)

variable {M c}

lemma ledgerEmpty (e : M.X (!c) = ∅) :
    M.edges = M.N + H (M.a c) (M.a (!c)) (M.r c) (M.r (!c)) - M.L c + M.K c := by
  have h : M.K (!c) = 0 := by simp [K,e]
  simpa [h,e,holes] using M.ledger c

lemma regularCount (empty : M.X (!c) = ∅)
    (alt : M.a c = 1 ∨ (M.alpha c = 0 ∧ M.r (!c) = 0))
    (top : ∀ x ∈ M.X c, M.k c x = M.a c)
    (l : M.L c = M.a c * M.alpha (!c)) :
    M.edges = M.N + M.score c := by
  have K' : M.K c = (M.X c).card*(M.a c - 1) := by
    rw [K,← mass]; exact sum_congr rfl fun x hx => by rw [top x hx]
  have e : M.r (!c) = M.alpha (!c) := by simp [r,empty]
  rw [ledgerEmpty empty,K',l,score,F,e]
  rcases alt with h|⟨h,f⟩
  · rw [h]; ring
  have b : M.alpha (!c) = 0 := e.symm.trans f
  have d : M.r c = (M.X c).card := by rw [r,h,zero_add]
  rw [b,d]; ring

lemma standardCount (s : M.standard c) : M.edges = M.N + M.score c := by
  obtain ⟨e,alt,top,n,u⟩ := s
  apply regularCount e alt
  · intro x hx
    obtain ⟨eq,f⟩ := top x hx
    have z : M.z c x = 0 := sum_eq_zero fun j hj => full_zero (f j hj)
    simp [k,cost,d,eq,e,z,a]
  have p : ∀ i ∈ M.A c, ∀ j ∈ M.A (!c), M.loss i j = M.excess j := by
    intro i hi j hj
    obtain ⟨z,hz,b⟩ := u i hi
    have h : M.block i j = (M.pool j).card := by
      unfold block
      rw [← mul_one ((M.pool j).card : ℤ),← mass]
      apply sum_congr rfl
      intro v hv
      unfold miss
      rw [sum_eq_single_of_mem z hz (by
        intro w hw ne; exact no (not_not.mpr ((b j hj v hv w hw).mpr ne)))]
      exact yes (fun g => (b j hj v hv z hz).mp g rfl)
    rw [loss,h,no (n i hi j hj),excess]; ring
  rw [L,a,← mass]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => p i hi j hj

lemma hotStandard (hb : 1 ≤ M.a (!c)) (p : 0 < M.r c + M.r (!c)) (h : M.Hot c) :
    M.standard c := by
  obtain ⟨zero,al,l,ha,top⟩ := h
  have beta : M.alpha (!c) = 0 := by
    have := M.alpha_nn (!c); unfold r at zero; omega
  have empty : M.X (!c) = ∅ := by
    unfold r at zero; apply card_eq_zero.mp; omega
  have sz : ∀ j ∈ M.A (!c), (M.pool j).card = 2 := by
    intro j hj
    have u := excess_bound hj; have v := ex_nn hj
    unfold excess at u v; omega
  have rich : ∀ x ∈ M.X c, M.I x = M.A c ∧ ∀ j ∈ M.A (!c), M.full x j := by
    intro x hx
    have t := top x hx
    have e := da hx
    have f := M.kd c x
    constructor
    · apply eq_of_subset_of_card_le (inside (mx.mp hx).1)
      unfold d a at *; omega
    intro j hj
    by_contra n
    have u : 1 ≤ M.z c x := (nonfull n).trans (pay hj (fun _ _ => M.miss_nn x _))
    have v := M.z_le c x
    unfold k at t; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M.X c).card by unfold r at p zero; omega)
  obtain ⟨eq,f⟩ := rich x hx
  have edge : ∀ i ∈ M.A c, ∀ j ∈ M.A (!c), ¬M.G i j :=
    fun i hi j hj g => edgeMiss (ma.mp hj).1 (ma.mp hi).1 (M.sym g)
      (mu.mp (mx.mp hx).1).1 (f j hj)
  refine ⟨empty,.inr ⟨al,zero⟩,rich,edge,?_⟩
  intro i hi
  have g := (mi.mp (show i ∈ M.I x by rw [eq]; exact hi)).2
  apply commonMark hi hb empty _ (fun j hj k hk _ =>
    ⟨x,(mx.mp hx).1,g,f j hj,f k hk⟩) (.inr sz)
  intro j hj v hv
  have li := vanish (s:=M.A c) (f:=fun i => ∑ j ∈ M.A (!c), M.loss i j)
    (fun _ h => sum_nonneg fun _ k => loss_nn h k) l.le hi
  have b := vanish (s:=M.A (!c)) (f:=M.loss i) (fun _ k => loss_nn hi k) li.le hj
  rw [loss,no (edge i hi j hj)] at b
  exact tight (blocked hi hj (mu.mp (mx.mp hx).1).1 g (f j hj))
    (by rw [sz j hj]; omega) hv

lemma coldBlock (h : M.Cold c) {i j} (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) :
    M.block i j = (M.pool j).card + bit (M.G i j) := by
  obtain ⟨ha,ge,e,_⟩ := h
  unfold L at e
  rw [singletonA ha hi,sum_singleton] at e
  have h' : ∀ j ∈ M.A (!c), M.excess j ≤ M.loss i j := by
    intro j hj
    have t := block_bound hi hj
    have u := one_size ha hi
    have l := excess_bound hj
    have z : M.alpha (!c) ≤ M.r (!c) := by unfold r; omega
    have f : M.excess j ≤ M.excess i := by unfold excess at *; omega
    rwa [min_eq_right f] at t
  have b := vanish (s:=M.A (!c)) (f:=fun j => M.loss i j - M.excess j)
    (fun j hj => sub_nonneg.mpr (h' j hj)) (by rw [sum_sub_distrib,e]; exact sub_nonpos.mpr le_rfl) hj
  (try dsimp only at b)
  unfold loss excess at b; omega

lemma coldOpt (hb : 1 ≤ M.a (!c)) (h : M.Cold c) (eq : M.edges = M.N + M.B c) :
    M.score c = M.B c := by
  obtain ⟨ha,_,e,z⟩ := h
  have f := F_le ha.ge hb (M.r_nn c) (M.r_nn (!c))
  refine le_antisymm f ?_
  have t := M.accounting c
  have u : M.K c = 0 := by simp [K,emptyX ha.le]
  have v : M.K (!c) = -((M.X (!c)).card : ℤ) := by
    have hv : (∑ y ∈ M.X (!c), M.k (!c) y) = 0 := sum_eq_zero z
    rw [K,sum_sub_distrib,hv,mass]; ring
  have a : M.r (!c) = M.alpha (!c) + (M.X (!c)).card := rfl
  rw [score,F]
  rw [ha] at t ⊢; linarith

/-- With just one center on the first side and at least two on the other,
optimality forces r > s. There are too many common full rows to support
even one shared vertex on the opposite side. -/
lemma coldStandard (hb : 2 ≤ M.a (!c)) (h : M.Cold c)
    (opt : M.score c = M.B c) (p : 0 < M.r c + M.r (!c)) : M.standard c := by
  have ha := h.1
  have ge := h.2.1
  have z := h.2.2.2
  have hs := M.r_nn (!c)
  have strict : M.r (!c) < M.r c := by
    by_cases he : M.r (!c) = 0
    · omega
    have u := F_le (a:=1) (b:=M.a (!c)) (r:=M.r c + 1) (s:=M.r (!c)-1)
      le_rfl (by omega) (by omega) (by omega)
    rw [show M.r c + 1 + (M.r (!c)-1) = M.r c + M.r (!c) by ring] at u
    rw [score,B,ha] at opt
    unfold F H at u opt; linarith
  obtain ⟨i,hi⟩ := someA ha.ge
  have sz := one_size ha hi
  have bounds : ∀ j ∈ M.A (!c), (M.pool j).card < (M.pool i).card := by
    intro j hj
    have t := excess_bound hj
    unfold excess at t; unfold r at strict sz; omega
  have noedge : ∀ j ∈ M.A (!c), ¬M.G i j := by
    intro j hj e
    have b := coldBlock h hi hj
    rw [yes e] at b
    exact (bounds j hj).ne (equalEdge hi hj e (bounds j hj).le b).1.symm
  have block : ∀ j ∈ M.A (!c), M.block i j = (M.pool j).card := by
    intro j hj; rw [coldBlock h hi hj,no (noedge j hj),add_zero]
  have rows : ∀ j ∈ M.A (!c), ∀ v ∈ M.pool j, M.miss v i = 1 := by
    intro j hj v hv
    exact tight (moreFull hi hj (by rw [block j hj]; exact_mod_cast bounds j hj))
      (block j hj).le hv
  have common : ∀ j ∈ M.A (!c), ∀ k ∈ M.A (!c), j ≠ k →
      (M.X (!c)).card < ((M.pool i).filter fun u => M.full u j ∧ M.full u k).card := by
    intro j hj k hk ne
    have b := commonCount hi hj hk (rows j hj) (rows k hk) (block j hj) (block k hk)
    have t : M.excess j + M.excess k ≤ M.alpha (!c) :=
      pay2 hj hk ne (fun _ h => ex_nn h)
    have := M.alpha_nn (!c)
    unfold excess at t; unfold r at strict sz; omega
  have empty : M.X (!c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨j,hj,k,hk,n⟩ := one_lt_card.mp (mx.mp hy).2
    have a := inside (mx.mp hy).1 hj
    have b := inside (mx.mp hy).1 hk
    exact (common j a k b n).not_ge (noSharedOpp hi a b n hy hj hk z)
  have single := singletonA ha hi
  refine ⟨empty,.inl ha,by simp [emptyX ha.le],?_,?_⟩
  · simpa only [single,mem_singleton,forall_eq] using
      (show ∀ l ∈ ({i} : Finset V), ∀ j ∈ M.A (!c), ¬M.G l j by simpa using noedge)
  rw [single]; simp only [mem_singleton,forall_eq]
  apply commonMark hi (by omega) empty rows _ (.inl hb)
  intro j hj k hk ne
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (common j hj k hk ne))
  have a := (mem_filter.mp hu).1
  exact ⟨u,poolU hi a,parent a,(mem_filter.mp hu).2⟩

/-- With two centers the deleted edges can encode any function with no
singleton fibers. The other possibility has two disjoint two-edge stars. -/
def mapped (M : Net V) (i j : V) :=
  ¬M.G i j ∧ (∀ v ∈ M.pool j, M.miss v i = 1) ∧
    ∀ u ∈ M.pool i, ¬M.full u j → 2 ≤ M.miss u j

def doubleStar (M : Net V) (i j : V) :=
  M.G i j ∧ (M.pool i).card = 3 ∧ (M.pool j).card = 3 ∧
    ∃ x ∈ M.pool i, ∃ y ∈ M.pool j, ∀ u ∈ M.pool i, ∀ v ∈ M.pool j,
      M.G u v ↔ (u = x ↔ v = y)

def exceptional (M : Net V) (c : Bool) :=
  M.a c = 1 ∧ M.a (!c) = 1 ∧ M.r (!c) ≤ M.r c ∧
  ∃ i ∈ M.A c, ∃ j ∈ M.A (!c), M.mapped i j ∨ M.doubleStar i j

lemma hub {i j : V} (hi : i ∈ M.A c) (hj : j ∈ M.A (!c)) (e : M.G i j)
    (b : M.block i j = (M.pool j).card + (1:ℤ)) :
    ∃ v ∈ M.pool j, M.miss v i = 2 ∧ ∀ w ∈ M.pool j, w ≠ v → M.miss w i = 1 := by
  have nn : ∀ v ∈ M.pool j, 0 ≤ M.miss v i - 1 :=
    fun v hv => sub_nonneg.mpr (nonfull (poolFull hi hj e v hv))
  have tot : (∑ v ∈ M.pool j, (M.miss v i - 1)) = 1 := by
    rw [sum_sub_distrib,mass]
    unfold block at b; linarith
  have big : ∃ v ∈ M.pool j, 2 ≤ M.miss v i := by
    by_contra! h
    have u := sum_nonpos (s:=M.pool j) (f:=fun v => M.miss v i - 1)
      (fun v hv => by (try dsimp only); have := h v hv; omega)
    (try dsimp only at u)
    omega
  obtain ⟨v,hv,t⟩ := big
  have q := pay hv nn
  refine ⟨v,hv,by omega,?_⟩
  intro w hw n
  have a := pay2 hw hv n nn
  have := nn w hw; omega

lemma hubs {i j x y : V} (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (p : (M.pool i).card = 3) (_hx : x ∈ M.pool i) (hy : y ∈ M.pool j)
    (h : ∀ u ∈ M.pool i, u ≠ x → M.miss u j = 1)
    (f : M.miss y i = 2) (g : ∀ v ∈ M.pool j, v ≠ y → M.miss v i = 1) :
    M.G x y ∧ ∀ u ∈ M.pool i, u ≠ x → ∀ v ∈ M.pool j, M.G u v ↔ v ≠ y := by
  have a : ∀ u ∈ M.pool i, u ≠ x → ∀ v ∈ M.pool j, M.G u v ↔ v ≠ y := by
    intro u hu n v hv
    have q := h u hu n
    have other : ∀ w ∈ M.pool j, w ≠ y → M.G u w := by
      intro w hw ne
      by_contra m
      have := noIsolated hi hj hu hw m (g w hw ne).le
      omega
    obtain ⟨w,hw,m⟩ := omitted q
    have ew : w = y := by by_contra ne; exact m (other w hw ne)
    exact ⟨fun e eq => m (by rw [ew,← eq]; exact e),other v hv⟩
  refine ⟨?_,a⟩
  by_contra n
  have t : M.miss y i = (M.pool i).card := by
    rw [miss,← mul_one ((M.pool i).card : ℤ),← mass]
    apply sum_congr rfl
    intro u hu
    apply yes
    intro e
    by_cases d : u = x
    · exact n (d ▸ M.sym e)
    exact (a u hu d y hy).mp (M.sym e) rfl
  omega

lemma stars {i j} (hi : i ∈ M.A c) (hj : j ∈ M.A (!c))
    (e : M.G i j) (p : (M.pool i).card = 3) (q : (M.pool j).card = 3)
    (b : M.block i j = (M.pool j).card + (1:ℤ)) : M.doubleStar i j := by
  have hi' : i ∈ M.A (!!c) := by simpa using hi
  obtain ⟨y,hy,dy,fy⟩ := hub hi hj e b
  obtain ⟨x,hx,dx,fx⟩ := hub hj hi' (M.sym e) (by rw [block_rev,b,p,q])
  obtain ⟨xy,a⟩ := hubs hi hj p hx hy fx dy fy
  obtain ⟨_,d⟩ := hubs hj hi' q hy hx fy dx fx
  refine ⟨e,p,q,x,hx,y,hy,?_⟩
  intro u hu v hv
  by_cases n : u = x
  · subst u
    by_cases m : v = y
    · simp [m,xy]
    rw [M.rev,d _ hv m _ hx]; simp [m]
  rw [a _ hu n _ hv]; simp [n]

lemma twoNec (ha : M.a c = 1) (hb : M.a (!c) = 1) (h : M.Cold c)
    (opt : M.score c = M.B c) (pos : 0 < M.r c + M.r (!c)) :
    ∃ d, M.exceptional d ∧ M.score d = M.B d := by
  obtain ⟨i,hi⟩ := someA ha.ge
  obtain ⟨j,hj⟩ := someA hb.ge
  have b := coldBlock h hi hj
  have p := one_size ha hi
  have q := one_size hb hj
  have ge := h.2.1
  by_cases e : M.G i j
  · rw [yes e] at b
    obtain ⟨eq,le⟩ := equalEdge hi hj e (by omega) b
    exact ⟨c,⟨ha,hb,ge,i,hi,j,hj,.inr (stars hi hj e (by omega) (by omega) b)⟩,opt⟩
  rw [no e,add_zero] at b
  by_cases t : ∀ v ∈ M.pool j, ¬M.full v i
  · have r := fun v hv => tight t b.le (v:=v) hv
    exact ⟨c,⟨ha,hb,ge,i,hi,j,hj,.inl ⟨e,r,fun _ hu => rowsTwo hi hj r hu⟩⟩,opt⟩
  push Not at t
  obtain ⟨v,hv,f⟩ := t
  have hi' : i ∈ M.A (!!c) := by simpa using hi
  have all := blocked hj hi' (mp.mp hv).1 (parent hv) f
  have u := block_ge all
  rw [block_rev] at u
  have eq : M.r c = M.r (!c) := by omega
  have r := fun w hw => tight all (by rw [block_rev]; omega) (v:=w) hw
  refine ⟨!c,⟨hb,by simpa using ha,by simp [eq],j,hj,i,hi',.inl
    ⟨fun g => e (M.sym g),r,fun _ hu => rowsTwo hj hi' r hu⟩⟩,?_⟩
  rw [B_rev,← opt,score,score,Bool.not_not,ha,hb,eq]

lemma exceptionCount (h : M.exceptional c) : M.edges = M.N + M.score c := by
  obtain ⟨ha,hb,_,i,hi,j,hj,p⟩ := h
  refine regularCount (emptyX hb.le) (.inl ha) (by simp [emptyX ha.le]) ?_
  rw [L,singletonA ha hi,singletonA hb hj,sum_singleton,sum_singleton,alpha,
    singletonA hb hj,sum_singleton,ha,one_mul,loss,excess]
  rcases p with ⟨e,r,_⟩ | ⟨e,pi,pj,x,hx,y,hy,u⟩
  · have b : M.block i j = (M.pool j).card := by
      rw [block,← mul_one ((M.pool j).card : ℤ),← mass]
      exact sum_congr rfl r
    rw [b,no e]; ring
  have miss : ∀ v ∈ M.pool j, M.miss v i = 1 + bit (v = y) := by
    intro v hv
    by_cases n : v = y
    · subst v
      have h : M.miss y i + 1 = 3 := by
        rw [miss,← show bit (x=x) = 1 from yes rfl]
        have h : (∑ a ∈ M.pool i, bit (a=x)) = 1 := by simp [bit,hx]
        rw [yes (show x=x from rfl),← h,← sum_add_distrib]
        have m : ∀ a ∈ M.pool i, bit (¬M.G y a) + bit (a=x) = 1 := by
          intro a ha
          rw [M.rev,u a ha y hy]
          by_cases d : a=x <;> simp [bit,d]
        rw [sum_congr rfl m,mass,pi]; norm_num
      rw [yes (show y=y from rfl)]; omega
    rw [no n,add_zero,Net.miss,sum_eq_single_of_mem x hx (by
      intro a ha ne; rw [M.rev,u a ha v hv]; simp [bit,n,ne])]
    rw [M.rev,u x hx v hv]; simp [bit,n]
  rw [block,sum_congr rfl miss,sum_add_distrib,yes e]
  simp [bit,hy]; ring

/-- Equality classification for positive excess. The ordinary case is the
marked construction. The second disjunct can occur only at γ = 2. -/
theorem classification (hg : 2 ≤ (M.D.card : ℤ)) (hn : 3*(M.D.card : ℤ) < Fintype.card V) :
    M.edges = total (Fintype.card V) M.D.card ↔
    ∃ c, 1 ≤ M.a c ∧ 1 ≤ M.a (!c) ∧ M.score c = M.B c ∧
      (M.standard c ∨ M.exceptional c) := by
  have be : ∀ d, M.N + M.B d = total (Fintype.card V) M.D.card := by
    intro d; rw [B,sizeA,params]; rfl
  have t : ∀ d, 0 < M.r d + M.r (!d) := by intro d; rw [params]; omega
  constructor
  · intro e
    obtain ⟨c,ha,hb,h⟩ := (M.analysis hg).2 (e.trans (be false).symm) (t false)
    rcases h with hot|cold
    · have st := hotStandard hb (t c) hot
      exact ⟨c,ha,hb,add_left_cancel ((standardCount st).symm.trans (e.trans (be c).symm)),.inl st⟩
    have opt := coldOpt hb cold (e.trans (be c).symm)
    by_cases b : 2 ≤ M.a (!c)
    · exact ⟨c,ha,hb,opt,.inl (coldStandard b cold opt (t c))⟩
    obtain ⟨d,p,q⟩ := twoNec cold.1 (by omega) cold opt (t c)
    exact ⟨d,p.1.ge,p.2.1.ge,q,.inr p⟩
  rintro ⟨c,_,_,e,h⟩
  have u : M.edges = M.N + M.score c := h.elim standardCount exceptionCount
  rw [u,e,be]

end
end KN.Net
