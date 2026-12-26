module
public import KSUrectPacket
public import KSUlocalCrude
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal U ULocal
noncomputable section
variable {V : Type} {E F : V → V → Prop} {i j y x : V} {d t K : ℕ}

theorem farther {n : ℕ} (h : near E n i j) (b : n ≤ d) : near E d i j := by
  induction b with
  | refl => exact h
  | step _ ih => exact near_more ih

theorem sig_transfer (se : rev E = E) (sf : rev F = F) {D : ℕ}
    (base : ∀ i, near E D y i → i ≠ y → ∀ j, E i j ↔ F i j)
    (n : ∀ x, near E d i x → near E D y x)
    (ne : i ≠ y) (b : below E (· ≠ y) d i j) :
    signal d E i j ↔ signal d F i j := by
  induction d generalizing i j with
  | zero => rfl
  | succ d ih =>
    rw [signal,signal,se,sf]
    have eq := base i (n _ (near_refl _ _ _)) ne
    simp_rw [← eq]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro kj
    apply forall_congr'
    intro e
    obtain ⟨nk,bk⟩ := b k kj (.inl e)
    exact not_congr (ih (fun x h => n x ⟨k,.inr (.inl e),h⟩) nk bk)

theorem below_less {D : ℕ} {P : V → Prop} (bd : below E P D i j) (h : d ≤ D) :
    below E P d i j := by
  induction d generalizing D i j with
  | zero => trivial
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      intro u ne e
      obtain ⟨p,b⟩ := bd u ne e
      exact ⟨p,ih b (by omega)⟩

theorem at_neighbor (se : rev E = E) (sf : rev F = F) {D : ℕ} (h : safe E D y)
    (base : ∀ i, near E (D+1) y i → i ≠ y → ∀ j, E i j ↔ F i j)
    (b : d ≤ D) (e : E y i) :
    signal d E i y ↔ signal d F i y := by
  obtain ⟨ne,below'⟩ := h i (.inl e)
  exact sig_transfer se sf base (fun x n => ⟨i,.inr (.inl e),farther n b⟩)
    ne (below_less below' b)

theorem root_transfer (se : rev E = E) (sf : rev F = F)
    (base : ∀ i, near E (t+1) y i → ∀ j, E i j ↔ F i j)
    (h : safe E t y) (b : d ≤ t) : root (d+1) E y ↔ root (d+1) F y := by
  rw [root,root,se,sf]
  simp_rw [← base y (near_refl _ _ _)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro e
  exact not_congr (at_neighbor se sf h (fun _ n _ => base _ n) b e)

theorem root_arrival (s : rev E = E) : root (2*t+1+1) E i ↔ ¬ Arrival E i (t+1) := by
  rw [root,s]
  simp only [Arrival,msg_signal,not_exists,not_and]
  exact forall_congr' fun j => by
    have e : E j i = E i j := congrFun (congrFun s i) j
    rw [e]

theorem sym_cut [DecidableEq V] (s : rev E = E) (P : Finset V) :
    rev (outside E P P) = outside E P P := by
  funext i j
  have a : E j i = E i j := congrFun (congrFun s i) j
  simp [rev,outside,a,and_comm]

variable [Fintype V] [DecidableEq V] {P W : Finset V}
def ext (E : V → V → Prop) (W : Finset V) := outside E W W

theorem untouched (s : rev E = E) (h : clean K (d+1) E y)
    (far : y ∉ spoiled E K (d+1) W) :
    y ∉ W ∧ ∀ h', h' < d → (root (h'+1) E y ↔ root (h'+1) (ext E W) y) := by
  have away (i : V) (n : near E (d+1) y i) :=
    avoid_spoiled far i (near_cap (clean_bounded h) n)
  refine ⟨away y (near_refl _ _ _),?_⟩
  intro r b
  have se : rev (ext E W) = ext E W := sym_cut s _
  rw [root,root,s,se]
  have eq : ∀ j, E y j ↔ ext E W y j := by
    intro j
    exact ⟨fun e => ⟨e,away y (near_refl _ _ _),away j ⟨j,.inr (.inl e),near_refl _ _ _⟩⟩,And.left⟩
  simp_rw [← eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro e
  obtain ⟨ne,bl⟩ := clean_safe h _ (.inl e)
  refine not_congr (sig_transfer (D := d) s se (fun i n _ j => ?_)
    (fun x n => ?_) ne (below_less bl b.le))
  · exact ⟨fun e => ⟨e,away i (near_more n),away j (near_append n (.inr (.inl e)))⟩,And.left⟩
  exact farther (show near E (r+1) y x from ⟨j,.inr (.inl e),n⟩) (by omega)
end
end URect
