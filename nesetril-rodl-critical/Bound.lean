module

public import Chain
@[expose] public section

open SimpleGraph Function Finset
namespace NR.Chain
variable {p r : ℕ} (C : Chain p r) (H : C.graph.Subgraph)

theorem localFit {j : Fin r} {z : Pos p} {f : X p r → Fin p}
    (hf : Away H (.inr (j,z)) f) (i : Fin r) (s : Bool) (ne : i ≠ j) :
    Fits C.v C.w (C.mask H i s) (f (anc (C.side i s))) (f (anc (C.side i (!s))))
      (f (term i (some s))) (f (term i none)) (f ∘ priv i s) := by
  refine ⟨fun a b e => hf _ _ e (by simp [priv,ne]) (by simp [priv,ne]),?_,?_⟩
  · intro a e
    have h := hf _ _ (show H.Adj (priv i s a) (C.fst i s a) from e)
      (by simp [priv,ne]) (by unfold fst; split <;> simp [term,anc,ne])
    simpa [fst,apply_ite] using h
  · intro a e
    have h := hf _ _ (show H.Adj (priv i s a) (C.snd i s a) from e)
      (by simp [priv,ne]) (by unfold snd; split <;> simp [term,anc,ne])
    simpa [snd,apply_ite] using h

theorem splice {l k r' : Fin r} (lk : l < k) (kr : k < r') {x y : Pos p}
    {f g : X p r → Fin p} (hf : Away H (.inr (l,x)) f) (hg : Away H (.inr (r',y)) g)
    (eq : f ∘ anc = g ∘ anc) (cut : f (anc (C.a k)) = f (anc (C.b k))) :
    H.coe.Colorable p := by
  have agree (a : A p) : g (anc a) = f (anc a) := congrFun eq.symm a
  let h := f (anc (C.a k))
  let pick := fun (i : Fin r) (z : Option Bool) =>
    if i < k ∨ (i = k ∧ (z = some false ∨ (z = none ∧ g (term k none) ≠ h))) then g else f
  let t := fun i z => pick i z (term i z)
  have safe (i : Fin r) (z : Option Bool) (a : A p) (e : H.Adj (term i z) (anc a)) :
      t i z ≠ f (anc a) := by
    unfold t pick
    split
    · rw [← agree]
      exact hg _ _ e (by simp [term]; grind) (by simp [anc])
    · exact hf _ _ e (by simp [term]; grind) (by simp [anc])
  suffices C.Legal H (f ∘ anc) t by
    obtain ⟨c,hc⟩ := C.assemble H this
    exact ⟨Coloring.mk (fun a => c a.val) fun e => hc _ _ e⟩
  constructor
  · exact fun a b e => hf _ _ e (by simp [anc]) (by simp [anc])
  · exact fun i z a _ _ => safe i z a
  · exact fun i _ => safe i _ _
  · exact fun i _ => safe i _ _
  · intro i j ij e
    by_cases lt : i < k
    · have le : j < k ∨ j = k := by omega
      have a : pick i (some true) = g := by simp [pick,lt]
      have b : pick j (some false) = g := by simp [pick,le]
      unfold t
      rw [a,b]
      exact hg _ _ e (by simp [term]; grind) (by simp [term]; grind)
    · have gt : k < j := by omega
      simp only [t,pick,lt,gt.ne',not_lt.mpr gt.le]
      simpa using hf _ _ e (by simp [term]; grind) (by simp [term]; grind)
  · intro i s
    simp only [comp_apply]
    rcases lt_trichotomy i k with lt | rfl | gt
    · have z := C.localFit H hg i s (by omega)
      rw [agree,agree] at z
      exact ⟨_,by simpa [t,pick,lt] using z⟩
    · have A : f (anc (C.side i s)) = h := by cases s <;> simp [side,h,cut]
      have B : f (anc (C.side i (!s))) = h := by cases s <;> simp [side,h,cut]
      rw [A,B]
      have mid : t i none ≠ h ∨ (t i none = g (term i none) ∧ t i none = f (term i none)) := by
        simp [t,pick]
        split <;> grind
      have orig : ∃ c, Fits C.v C.w (C.mask H i s) h h (t i (some s))
          (pick i (some s) (term i none)) c := by
        cases s
        · have z := C.localFit H hg i false (by omega)
          rw [agree,agree,A,B] at z
          exact ⟨_,by simpa [t,pick] using z⟩
        · have z := C.localFit H hf i true (by omega)
          rw [A,B] at z
          exact ⟨_,by simpa [t,pick] using z⟩
      obtain ⟨c,hc⟩ := orig
      rcases mid with hn | ⟨a,b⟩
      · exact reset_middle _ _ _ C.vw (Fintype.card_fin p) C.hp hn c hc
      · have m : t i none = pick i (some s) (term i none) := by unfold pick; split <;> assumption
        rw [m]
        exact ⟨c,hc⟩
    · exact ⟨_,by simpa [t,pick,gt.ne',not_lt.mpr gt.le] using C.localFit H hf i s (by omega)⟩

def Covers (d : ℕ) : Prop :=
  ∀ l j : Fin r, l.val+d < j.val → ∀ a b : A p, a ≠ b →
    ∃ k, l < k ∧ k < j ∧ C.a k = a ∧ C.b k = b

def limit (p d : ℕ) :=
  Fintype.card (A p ⊕ (Fin (d+1) × Pos p)) * p^(p+1)

theorem bounded {d : ℕ} (cov : C.Covers d) (hc : Critical H.coe (p+1)) :
    Nat.card H.verts ≤ limit p d := by
  let lab : X p r → A p ⊕ (Fin (d+1) × Pos p)
    | .inl a => .inl a
    | .inr (i,z) => .inr (⟨i.val % (d+1),Nat.mod_lt _ (by omega)⟩,z)
  have combine (i j : Fin r) (lt : i < j) (same : i.val % (d+1) = j.val % (d+1))
      (z : Pos p) (f g : X p r → Fin p)
      (hf : Away H (.inr (i,z)) f) (hg : Away H (.inr (j,z)) g)
      (eq : f ∘ anc = g ∘ anc) : H.coe.Colorable p := by
    have gap : i.val+d < j.val := by
      have h1 := Nat.mod_add_div i.val (d+1)
      have h2 := Nat.mod_add_div j.val (d+1)
      have h3 : i.val / (d+1) < j.val / (d+1) := by
        by_contra! h
        have := Nat.mul_le_mul_left (d+1) h
        omega
      have h4 := Nat.mul_le_mul_left (d+1) (Nat.succ_le_of_lt h3)
      rw [Nat.mul_succ] at h4
      omega
    obtain ⟨a,b,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ (anc (p := p) (r := r)))
      (by simp [A])
    obtain ⟨k,ik,kj,ha,hb⟩ := cov i j gap a b ne
    exact C.splice H ik kj hf hg eq (by rw [ha,hb]; exact h)
  apply bound_of_splicing hc (by have := C.hp; omega) lab anc
  rintro (a|⟨i,z⟩) (b|⟨j,w⟩) same ne f g hf hg eq <;> simp [lab,Fin.ext_iff] at same ne
  · exact (ne same).elim
  · obtain ⟨h,rfl⟩ := same
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact combine i j lt h z f g hf hg eq
    · exact (ne rfl rfl).elim
    · exact combine j i gt h.symm z g f hg hf eq.symm

abbrev count (p : ℕ) := Fintype.card (A p × A p)
theorem count_pos (p : ℕ) : 0 < count p := Fintype.card_pos
noncomputable def pair (p m : ℕ) : A p × A p :=
  (Fintype.equivFin _).symm ⟨m % count p,Nat.mod_lt _ (count_pos p)⟩

variable (hp : 3 ≤ p)
include hp
theorem spare (a b : A p) : ∃ c, c ≠ a ∧ c ≠ b :=
  third (by omega) a b

noncomputable def other (a b : A p) := Classical.choose (spare hp a b)
theorem other_ne (a b : A p) : other hp a b ≠ a ∧ other hp a b ≠ b :=
  Classical.choose_spec (spare hp a b)

noncomputable def point (m : ℕ) : A p :=
  let a := (pair p (m/5)).1
  let b := (pair p (m/5)).2
  let c := if a = b then other hp a b else b
  match m%5 with
  | 1 => other hp 0 a
  | 2 => a
  | 3 => c
  | 4 => other hp c 0
  | _ => 0

theorem consecutive (m : ℕ) : point hp (m+1) ≠ point hp m := by
  have f := other_ne hp
  have cases' : m%5 = 0 ∨ m%5 = 1 ∨ m%5 = 2 ∨ m%5 = 3 ∨ m%5 = 4 := by omega
  by_cases h : m%5 = 4
  · have h' : (m+1)%5 = 0 := by omega
    simp [point,h,h']
    exact (f _ _).2.symm
  have e : (m+1)/5 = m/5 := by omega
  have e' : (m+1)%5 = m%5+1 := by omega
  rcases cases' with h0|h1|h2|h3|h4
  · simpa [point,e,e',h0] using (f 0 (pair p (m/5)).1).1
  · simpa [point,e,e',h1] using (f 0 (pair p (m/5)).1).2.symm
  · simp [point,e,e',h2]
    split <;> grind
  · simp [point,e,e',h3]
    exact (f _ _).1
  · contradiction

noncomputable def make (hr : 0 < r) : Chain p r where
  hp := hp
  hr := hr
  a i := point hp (i.val+1)
  b i := point hp i.val
  diff _ := consecutive hp _
  link _ _ h := congrArg _ h

theorem coverage (hr : 0 < r) : (make hp hr).Covers (10 * count p) := by
  intro l j gap a b ne
  let t := Fintype.equivFin (A p × A p) (b,a)
  let q := (l.val/5) / count p
  let m := count p * (q+1) + t.val
  have ht : t.val < count p := t.isLt
  have hm : pair p m = (b,a) := by
    unfold pair
    have eq : m % count p = t.val := by
      unfold m
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ht]
    rw [show (⟨m % count p,Nat.mod_lt _ (count_pos p)⟩ : Fin (count p)) = t from Fin.ext eq]
    exact (Fintype.equivFin _).symm_apply_apply _
  have e : l.val/5 % count p + count p * q = l.val/5 := Nat.mod_add_div _ _
  have hlt := Nat.mod_lt (l.val/5) (count_pos p)
  have bounds : l.val < 5*m+2 ∧ 5*m+2 < j.val := by
    unfold m
    rw [Nat.mul_succ]
    omega
  let i : Fin r := ⟨5*m+2,by omega⟩
  refine ⟨i,bounds.1,bounds.2,?_,?_⟩
  · change point hp (5*m+2+1) = a
    rw [show 5*m+2+1 = 5*m+3 by omega]
    simp [point,Nat.mul_add_div (show 5 > 0 by omega),hm,ne.symm]
  · change point hp (5*m+2) = b
    simp [point,Nat.mul_add_div (show 5 > 0 by omega),hm]
