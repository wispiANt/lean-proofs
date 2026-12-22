module

public import EH26.MarkerData

/-! The simultaneous step. A passive copy keeps its archive and
accepts whichever successor the active copy requires. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

variable {D : Type}

structure Table (k : Nat) (C : Calendar) (S : System D) where
  count : Nat
  row : Nat → Copy
  valid : ∀ r < count, (row r).Valid C S k
  sorted : ∀ r s, r < s → s < count → (row r).group < (row s).group
  unique : ∀ r < count, ∀ j < count, ∀ s, (row r).Uses C s → (row j).Uses C s → r = j

abbrev Address := Nat → Leaves
abbrev Response := Nat → ReplySlot

namespace Table
variable {k : Nat} {C : Calendar} {S : System D} (T : Table k C S)

def labels (r : Nat) := (T.row r).code

def arena : Arena k T.count T.labels where
  stop := C.stop
  level := C.level
  tree r := (T.row r).tree
  order := C.order
  refine r hr := (T.valid r hr).2
  owner r hr j hj t x y hx hy px py :=
    T.unique r hr j hj (C.slot t) ⟨x,hx,t,rfl,px⟩ ⟨y,hy,t,rfl,py⟩

def Accept (L : Address) (w : Word) := ∀ r < T.count, L r (key w r)

def answers (s : Nat) (w : Word) : Response :=
  fun r => if r < T.count then (T.row r).read C s (key w r) else fun _ => 0

def narrow (s : Nat) (L : Address) (b : Response) : Address :=
  fun r => (T.row r).child C s (L r) (b r)

def save (C : Calendar) (s : Nat) (G z : Archive) : Archive :=
  fun r => patch C s (G r) (z r)

def Good (f s : Nat) (L : Address) (G : Archive) (d : D) :=
  ∀ r < T.count, (∀ x, L r x → (T.row r).leaves x) ∧ Q C S (T.row r) f s (L r) (G r) d

variable {T} {s f : Nat} {L : Address} {w : Word} {G : Archive} {d : D}

theorem Accept.narrow (h : T.Accept L w) (s : Nat) :
    T.Accept (T.narrow s L (T.answers s w)) w := by
  intro r hr
  exact ⟨h r hr,by rw [answers,if_pos hr]⟩

theorem Good.step (h : T.Good (f+1) s L G d) :
    ∃ z : Archive, ∀ w, T.Accept L w →
      ∃ e, S.member s d e ∧
        T.Good f (s+1) (T.narrow s L (T.answers s w)) (save C s G z) e := by
  have sub (w : Word) (r : Nat) (hr : r < T.count) (x : Nat)
      (hx : T.narrow s L (T.answers s w) r x) : (T.row r).leaves x :=
    (h r hr).1 x hx.1
  have passive (z : Archive) (w : Word) (hw : T.Accept L w) (e : D) (m : S.member s d e)
      (r : Nat) (hr : r < T.count) (p : ¬(T.row r).Active C s (L r)) (eq : z r = G r) :
      Q C S (T.row r) f (s+1) (T.narrow s L (T.answers s w) r) (save C s G z r) e := by
    rw [narrow,answers,if_pos hr,save,eq]
    exact passive_step (h r hr).2 p (hw r hr) m
  by_cases a : ∃ i < T.count, (T.row i).Active C s (L i)
  · obtain ⟨i,hi,p⟩ := a
    obtain ⟨offer,all⟩ := active_step (h i hi).2 p
    let z : Archive := fun r => if r = i then offer else G r
    refine ⟨z,fun w hw => ?_⟩
    obtain ⟨e,m,q⟩ := all _ (hw i hi)
    refine ⟨e,m,fun r hr => ⟨sub w r hr,?_⟩⟩
    by_cases eq : r = i
    · subst r
      rw [narrow,answers,if_pos hi,save,show z i = offer from if_pos rfl]
      exact q
    · apply passive z w hw e m r hr _ (if_neg eq)
      rintro ⟨x,hx,u⟩
      obtain ⟨y,hy,v⟩ := p
      exact eq (T.unique _ hr _ hi s ⟨x,(h r hr).1 _ hx,u⟩ ⟨y,(h i hi).1 _ hy,v⟩)
  · refine ⟨G,fun w hw => ?_⟩
    obtain ⟨e,m⟩ := S.total s d
    exact ⟨e,m,fun r hr => ⟨sub w r hr,
      passive G w hw e m r hr (fun p => a ⟨r,hr,p⟩) rfl⟩⟩

theorem Good.finish (h : T.Good 0 s L G d) (hw : T.Accept L w) : T.arena.Finish w G :=
  ⟨S.point d,fun r => S.band d (T.row r).group,fun r hr =>
    (show ∀ x, L r x → LegalPlay _ _ x _ _ _ from (h r hr).2) _ (hw r hr),
    fun _ _ lt hj => S.apart _ _ _ (T.sorted _ _ lt hj) (T.valid _ hj).1⟩

end Table

end EH26.Geo.Words.Game.Marker
