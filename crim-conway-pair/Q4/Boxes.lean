module

public import Q4.Language

@[expose] public section

namespace Crim.Bridge

theorem peelL (i u) : Next (F i ++ u) u :=
  ⟨i,0,by simpa [A] using (show Cut (F i ++ u) (B i ++ u) from
    ⟨[],a,B i ++ u,rfl,rfl⟩)⟩
theorem peelR (u j) : Next (u ++ G j) u :=
  ⟨0,j,⟨u ++ A j,b,[],by simp [G],by simp [B]⟩⟩

theorem sameRows {u v} (l : Live u) (r : Live v) (e : rows u = rows v) : u = v := by
  rw [← decode (.inr l),← decode (.inr r),e]

/-- In an odd box with live middle, an odd successor must be an end peel. -/
theorem oddEnd {i j u v} (l : Live u) (o : (box i u j).length % 2 ≠ 0)
    (r : Live v) (p : v.length % 2 ≠ 0) (m : Next (box i u j) v) :
    v = u ++ G j ∨ v = F i ++ u := by
  obtain ⟨s,t,x,c,y,h,e⟩ := m
  have z : rows v = rows (x ++ y) := by rw [← e,trimR,trimL]
  by_cases hx : x = []
  · subst x
    simp [box,F] at h
    left
    apply sameRows r (rightLive (.inr l) (.inr l))
    rw [z,List.nil_append,← h.2,trimL]
  by_cases hy : y = []
  · subst y
    have a : (F i ++ u ++ A j) ++ [b] = x ++ [c] := by simpa [box,G] using h
    have eq := List.append_inj_left a (by have := congrArg List.length a; simp at this; simp [A]; omega)
    right
    apply sameRows r (leftLive (.inr l) (.inr l))
    rw [z,List.append_nil,← eq,trimR]
  have d := sameRows r (interior (liveBox i u j) h hx hy) z
  rw [d] at p
  rw [h] at o
  simp only [List.length_append,List.length_cons] at o p
  omega

def Earlier (n : Nat) := ∀ w : Word, w.length < n → Live w → w.length % 2 = 0 →
  (One w ↔ S w) ∧ (¬ P w → ¬ S w → ∃ v, Live v ∧ Next w v ∧ v.length % 2 ≠ 0 ∧ One v)

def Witness (w : Word) := ∃ v, Live v ∧ Next w v ∧ v.length % 2 ≠ 0 ∧ One v

theorem oddWin {w} (l : Live w) (o : w.length % 2 ≠ 0) : ¬ P w :=
  fun h => o ((classification w (.inr l)).even h)

theorem boxWitness {w i u j} (ih : Earlier w.length)
    (free : ∀ x y, Live x → Next w x → Next x y → ¬ S y)
    (l : Live u) (m : Next w (box i u j)) (o : (box i u j).length % 2 ≠ 0)
    (ok : (i % 2 = 0 ∧ j % 2 = 0) ∨ One u) : Witness w := by
  have r := liveBox i u j
  refine ⟨_,r,m,o,makeOne r (oddWin r o) ?_⟩
  intro v lv c p
  by_cases e : v.length % 2 = 0
  · exact free _ _ r m c ((ih v (Nat.lt_trans (shorter c) (shorter m)) lv e).1.mp p)
  have d := oddEnd l o lv e c
  rcases ok with ⟨a,b⟩|z
  · rw [lenBox] at o
    rcases d with rfl|rfl <;> simp at e <;> omega
  rcases d with rfl|rfl
  · exact excludes lv (peelR u j) p z
  exact excludes lv (peelL i u) p z

theorem hook {i j} (e : (box i [] j).length % 2 = 0) (p : ¬ P (box i [] j)) :
    S (box i [] j) := by
  have z := e
  rw [lenBox,List.length_nil] at z
  by_cases hi : i = 0
  · subst i
    apply subC
    exact .inl (.inl (.inr ⟨j+1,by omega,by simp [box,F,G,A,B,List.replicate_succ]⟩))
  by_cases hj : j = 0
  · subst j
    apply subC
    exact .inl (.inl (.inl ⟨i+1,by omega,by simp [box,F,G,A,B,List.replicate_succ']⟩))
  apply False.elim
  apply p
  by_cases a : i % 2 = 0
  · exact blocked_even e (.inl rfl) (.inl (by omega)) (.inl (by omega)) a (by omega)
  exact (paired (allBelow _) (Nat.le_refl _) e (.inl rfl) (by omega) (by omega)).mpr empty

theorem outside {w} (ih : Earlier w.length) (l : Live w) (e : w.length % 2 = 0)
    (p : ¬ P w) (s : ¬ S w)
    (free : ∀ x y, Live x → Next w x → Next x y → ¬ S y) : Witness w := by
  obtain ⟨i,u,j,v,rfl⟩ := decomp l
  have lu := v.resolve_left (by intro h; subst u; exact s (hook e p))
  have z := e
  rw [lenBox] at z
  by_cases a : i % 2 = 0
  · have b : j % 2 ≠ 0 := fun b => p (blocked_even e v (.inr lu) (.inr lu) a b)
    cases j with
    | zero => omega
    | succ k => exact boxWitness ih free lu (direct (cutG i u k)) (by simp; omega) (.inl ⟨a,by omega⟩)
  by_cases b : j % 2 = 0
  · cases i with
    | zero => omega
    | succ k => exact boxWitness ih free lu (direct (cutF k u j)) (by simp; omega) (.inl ⟨by omega,b⟩)
  have pu : ¬ P u := fun h =>
    p ((paired (allBelow _) (Nat.le_refl _) e v (by omega) (by omega)).mpr h)
  have su := free _ _ (leftLive v (.inr lu)) (peelR (F i ++ u) j) (peelL i u)
  obtain ⟨t,lt,⟨r,d,c⟩,ot,g⟩ := (ih u (by simp; omega) lu (by omega)).2 pu su
  have eq : box i (B r ++ t ++ A d) j = box (i+r) t (d+j) := by
    simp [box,F,G,A,B,← List.replicate_append_replicate]
  have m := cutInner i j c
  rw [eq] at m
  have sz : (B r ++ t ++ A d).length + 1 = u.length := by
    obtain ⟨x,f,y,h,h'⟩ := c
    rw [h',h]; simp; omega
  simp [A,B] at sz
  exact boxWitness ih free lt (direct m) (by simp; omega) (.inr g)
