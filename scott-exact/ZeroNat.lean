module

public import ZeroInteger
public import Lanes

@[expose] public section

namespace TwoColours.Zero

structure Tile where
  a : ℕ
  width : ℕ
  d : ℕ
  extra : ℕ
  M : ℕ
  T : ℕ
  U : ℕ

namespace Tile

def gain (w : Tile) (Q e u : ℕ) :=
  let q := (e-(w.a+w.width))*w.T
  (w.M*Q*w.d + (w.M*Q-(u*Q+q))*w.extra)*w.width

def loss (w : Tile) (e : ℕ) := (e-(w.a+w.width))*w.T*w.d*w.width

def mass (w : Tile) (Q : ℕ) := Q*w.d*w.width

def pos (w : Tile) (Q e u t : ℕ) := w.gain Q e u - (w.loss e + t*w.mass Q)

def run (Q u U₀ e : ℕ) (last : ℕ → ℕ) (g l m : ℕ) : List Tile → Bool
  | [] => decide (last U₀ + g ≤ l + U₀*m)
  | w::ws => decide (w.pos Q e u w.U + last w.U + g ≤ l + w.U*m) &&
      run Q u U₀ e last (g+w.gain Q e u) (l+w.loss e) (m+w.mass Q) ws

/-- The specification: every tile is an endpoint and scans all later tiles.
The kernel evaluates `check` below, which runs all these scans together. -/
def slow (Q u U₀ : ℕ) : List Tile → Bool
  | [] => true
  | w::ws => decide (w.M ≤ w.U) &&
      run Q u U₀ w.a (w.pos Q w.a u) 0 0 0 ws && slow Q u U₀ ws

def row (w : Tile) : ZRow :=
  ⟨w.a,w.a+w.width,w.d,w.d+w.extra,w.M,w.T,w.U⟩

private lemma cast_sub (x y : ℕ) :
    ((x-y:ℕ):ℤ) = max 0 ((x:ℤ)-y) := by omega

lemma inc_eq (w : Tile) (Q e u t : ℕ) :
    w.row.inc Q e u t = (w.gain Q e u:ℤ) - w.loss e - t*(w.mass Q:ℤ) := by
  let g := ((w.M:ℤ)-u)*Q - max 0 ((e:ℤ)-(w.a+w.width))*w.T
  have he : max (g*w.d) (g*(w.d+(w.extra:ℤ))) = g*w.d + max 0 g*w.extra := by
    rw [mul_add, max_mul_of_nonneg _ _ (Int.natCast_nonneg w.extra),zero_mul]
    omega
  have hq : (w.M:ℤ)*Q-((u:ℤ)*Q+max 0 ((e:ℤ)-(w.a+w.width))*w.T) = g := by
    unfold g; ring
  simp only [ZRow.inc,row,gain,loss,mass,Nat.cast_mul,Nat.cast_add,cast_sub]
  rw [he,hq]
  unfold g
  ring

lemma pos_eq (w : Tile) (Q e u t : ℕ) :
    (w.pos Q e u t:ℤ) = max 0 (w.row.inc Q e u t) := by
  rw [pos,cast_sub,Nat.cast_add,Nat.cast_mul,inc_eq,sub_add_eq_sub_sub]

lemma run_ok {Q u U₀ e : ℕ} {z : ℕ → ℕ} {last : ℤ → ℤ}
    (hz : ∀ t : ℕ, last t = z t) {g l m : ℕ} {y : ℤ} {ws : List Tile}
    (hm : (m:ℤ) = y*Q) (ok : run Q u U₀ e z g l m ws = true) :
    ZRow.run Q u U₀ e last ((g:ℤ)-l-u*(m:ℤ)) y (ws.map row) = true := by
  induction ws generalizing g l m y with
  | nil =>
    simp only [run,decide_eq_true_eq] at ok
    simp only [List.map_nil,ZRow.run,decide_eq_true_eq,hz]
    have h : ((z U₀ + g:ℕ):ℤ) ≤ ((l+U₀*m:ℕ):ℤ) := by exact_mod_cast ok
    push_cast at h
    rw [hm] at h ⊢
    linarith
  | cons w ws ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,ZRow.run,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · change max 0 (w.row.inc Q e u w.U) + (last w.U + _ - ((w.U:ℤ)-u)*y*Q) ≤ 0
      rw [hz,← pos_eq]
      have h : ((w.pos Q e u w.U + z w.U + g:ℕ):ℤ) ≤ ((l+w.U*m:ℕ):ℤ) :=
        by exact_mod_cast ok.1
      push_cast at h
      rw [hm] at h ⊢
      linarith
    · have h : ((m+w.mass Q:ℕ):ℤ) = (y+w.row.mass)*Q := by
        simp only [mass,row,ZRow.mass,Nat.cast_add,Nat.cast_mul,hm]
        ring
      have H := ih h ok.2
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at H
      rw [inc_eq]
      convert H using 2
      ring

/-! ### All scans at once

One lane per endpoint already passed. The lanes hold the endpoint e, the gain
and mass of its own tile (lg, lm), and its three accumulators. -/

open Lanes

structure Lane where
  e : ℕ
  lg : ℕ
  lm : ℕ
  g : ℕ
  l : ℕ
  m : ℕ

/-- Bits of a lane, without the guard bit. All sizes are checked. -/
def bits : ℕ := 199

/-- H and O hold 2^bits and 1 in every lane, c is the least endpoint so far,
s the length in bits, and Gb, Lb, Mb bound the accumulators. -/
def go (Q u U₀ : ℕ) : List Tile → (c s H O E LG LM G L M Gb Lb Mb : ℕ) → Bool
  | [], _, _, H, _, _, LG, LM, G, L, M, Gb, Lb, Mb =>
    Nat.ble (Nat.mul 2 Gb) (Nat.pow 2 bits) &&
    (Nat.ble (Nat.succ (Nat.add Lb (Nat.mul U₀ Mb))) (Nat.pow 2 bits) &&
    leq H (Nat.add (sat bits H LG (Nat.mul LM U₀)) G) (Nat.add L (Nat.mul M U₀)))
  | w::ws, c, s, H, O, E, LG, LM, G, L, M, Gb, Lb, Mb =>
    let b := Nat.add w.a w.width
    let K := Nat.sub (Nat.mul w.M Q) (Nat.mul u Q)
    let y := Nat.mul (Nat.mul (Nat.mul w.M Q) w.d) w.width
    let z := Nat.mul w.extra w.width
    let v := Nat.mul w.d w.width
    let n := Nat.mul Q v
    let r := Nat.mul Q w.T
    let gb := Nat.add y (Nat.mul K z)
    let lb := Nat.mul r v
    let q := Nat.mul (Nat.sub E (Nat.mul O b)) w.T
    let g := Nat.add (Nat.mul O y) (Nat.mul (sat bits H (Nat.mul O K) q) z)
    let l := Nat.mul q v
    Nat.ble w.M w.U && (Nat.ble b c &&
    (Nat.ble (Nat.succ (Nat.add r K)) (Nat.pow 2 bits) &&
    (Nat.ble (Nat.succ (Nat.add gb (Nat.mul 2 Gb))) (Nat.pow 2 bits) &&
    (Nat.ble (Nat.succ (Nat.add (Nat.add Lb lb) (Nat.mul w.U (Nat.add Mb n))))
      (Nat.pow 2 bits) &&
    (leq H (Nat.add (Nat.add (sat bits H g (Nat.add l (Nat.mul O (Nat.mul w.U n))))
        (sat bits H LG (Nat.mul LM w.U))) G) (Nat.add L (Nat.mul M w.U)) &&
    go Q u U₀ ws w.a (Nat.add s (Nat.succ bits))
      (Nat.add H (Nat.shiftLeft (Nat.pow 2 bits) s)) (Nat.add O (Nat.shiftLeft 1 s))
      (Nat.add E (Nat.shiftLeft w.a s)) (Nat.add LG (Nat.shiftLeft gb s))
      (Nat.add LM (Nat.shiftLeft n s)) (Nat.add G g) (Nat.add L l)
      (Nat.add M (Nat.mul O n)) (Nat.add Gb gb) (Nat.add Lb lb) (Nat.add Mb n))))))

def check (Q u U₀ : ℕ) (ws : List Tile) : Bool := go Q u U₀ ws Q 0 0 0 0 0 0 0 0 0 0 0 0

private def Lane.run (Q u U₀ : ℕ) (r : Lane) (ws : List Tile) :=
  Tile.run Q u U₀ r.e (fun t => r.lg - t*r.lm) r.g r.l r.m ws

private def Lane.next (Q u : ℕ) (w : Tile) (r : Lane) : Lane :=
  ⟨r.e,r.lg,r.lm,r.g+w.gain Q r.e u,r.l+w.loss r.e,r.m+w.mass Q⟩

private def Lane.Fits (Q c Gb Lb Mb : ℕ) (r : Lane) : Prop :=
  c ≤ r.e ∧ r.e ≤ Q ∧ r.lg ≤ Gb ∧ r.lm ≤ Mb ∧ r.g ≤ Gb ∧ r.l ≤ Lb ∧ r.m ≤ Mb

private lemma go_ok {Q u U₀ : ℕ} (ws : List Tile) : ∀ (rs : List Lane) (c Gb Lb Mb : ℕ),
    c ≤ Q → (∀ r ∈ rs, r.Fits Q c Gb Lb Mb) →
    go Q u U₀ ws c ((bits+1)*rs.length) (pk bits (fun _ => 2^bits) rs) (pk bits (fun _ => 1) rs)
      (pk bits Lane.e rs) (pk bits Lane.lg rs) (pk bits Lane.lm rs) (pk bits Lane.g rs)
      (pk bits Lane.l rs) (pk bits Lane.m rs) Gb Lb Mb = true →
    (∀ r ∈ rs, r.run Q u U₀ ws = true) ∧ slow Q u U₀ ws = true := by
  induction ws with
  | nil =>
    intro rs c Gb Lb Mb _ hr ok
    simp only [go,Bool.and_eq_true,Nat.ble_eq,Nat.succ_eq_add_one,Nat.add_eq,Nat.mul_eq,
      Nat.pow_eq] at ok
    obtain ⟨h1,h2,h3⟩ := ok
    refine ⟨fun r hr' => ?_,rfl⟩
    have hU (r) (h : r ∈ rs) : r.lm*U₀ ≤ U₀*Mb ∧ r.m*U₀ ≤ U₀*Mb := by
      obtain ⟨_,_,_,h4,_,_,h7⟩ := hr r h
      rw [mul_comm _ U₀,mul_comm _ U₀]
      exact ⟨Nat.mul_le_mul_left _ h4,Nat.mul_le_mul_left _ h7⟩
    rw [pk_mul,pk_mul,sat_ok
      (fun r h => by obtain ⟨_,_,h3,_⟩ := hr r h; have := hU r h; have := Nat.two_pow_pos bits; omega)
      (fun r h => by have := hU r h; omega),pk_add,pk_add] at h3
    have h := leq_ok
      (fun r h => by obtain ⟨_,_,h3,_,h5,_⟩ := hr r h; omega)
      (fun r h => by obtain ⟨_,_,_,_,_,h6,_⟩ := hr r h; have := hU r h; omega) h3 r hr'
    simp only [Lane.run,Tile.run,decide_eq_true_eq]
    rw [mul_comm U₀,mul_comm U₀]
    exact h
  | cons w ws ih =>
    intro rs c Gb Lb Mb hc hr ok
    simp only [go,Bool.and_eq_true,Nat.ble_eq,Nat.succ_eq_add_one,Nat.add_eq,Nat.mul_eq,
      Nat.sub_eq,Nat.pow_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq] at ok
    obtain ⟨hMU,hb,h1,h2,h3,h4,h5⟩ := ok
    set K := w.M*Q-u*Q with hK
    set v := w.d*w.width with hv
    set gb := w.M*Q*w.d*w.width + K*(w.extra*w.width) with hgb
    have p0 := Nat.two_pow_pos bits
    have hn : Q*v = w.mass Q := by rw [hv,mass]; ring
    -- each lane of the wide operations
    have eqq : (pk bits Lane.e rs - pk bits (fun _ => 1) rs*(w.a+w.width))*w.T =
        pk bits (fun r => (r.e-(w.a+w.width))*w.T) rs := by
      rw [← pk_mul]
      congr 1
      apply Nat.sub_eq_of_eq_add
      rw [pk_mul,pk_add]
      refine pk_congr fun r h => ?_
      have := (hr r h).1
      omega
    have hq (r) (h : r ∈ rs) : (r.e-(w.a+w.width))*w.T ≤ Q*w.T :=
      Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hr r h).2.1)
    have hgain (e : ℕ) : w.gain Q e u =
        w.M*Q*w.d*w.width + (K-(e-(w.a+w.width))*w.T)*(w.extra*w.width) := by
      simp only [gain]
      rw [Nat.sub_add_eq,← hK]
      ring
    have eqg : pk bits (fun _ => 1) rs*(w.M*Q*w.d*w.width) +
        sat bits (pk bits (fun _ => 2^bits) rs) (pk bits (fun _ => 1) rs*K)
          (pk bits (fun r => (r.e-(w.a+w.width))*w.T) rs)*(w.extra*w.width) =
        pk bits (fun r => w.gain Q r.e u) rs := by
      rw [pk_mul,pk_mul,sat_ok (fun r _ => by omega) (fun r h => by have := hq r h; omega),
        pk_mul,pk_add]
      refine pk_congr fun r _ => ?_
      rw [hgain,one_mul,one_mul]
    have eql : pk bits (fun r => (r.e-(w.a+w.width))*w.T) rs*v =
        pk bits (fun r => w.loss r.e) rs := by
      rw [pk_mul]
      exact pk_congr fun r _ => by rw [loss,hv]; ring
    have gle (e : ℕ) : w.gain Q e u ≤ gb := by
      rw [hgain,hgb]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    have lle (r) (h : r ∈ rs) : w.loss r.e ≤ Q*w.T*v := by
      rw [loss,mul_assoc _ w.d]
      exact Nat.mul_le_mul_right _ (hq r h)
    have hU (x) (h : x ≤ Mb) : x*w.U ≤ w.U*Mb := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ h
    rw [mul_add] at h3
    rw [eqq,eqg,eql] at h4 h5
    rw [hn] at h3 h4 h5
    have hlen : (rs.map (Lane.next Q u w)).length = rs.length := List.length_map ..
    have psh (f : Lane → ℕ) (x : ℕ) (h : f ⟨w.a,gb,w.mass Q,0,0,0⟩ = x) :
        pk bits f (rs.map (Lane.next Q u w) ++ [⟨w.a,gb,w.mass Q,0,0,0⟩]) =
          pk bits (fun r => f (r.next Q u w)) rs + x*2^((bits+1)*rs.length) := by
      rw [pk_push,hlen,h,pk_map]
    have H := ih (rs.map (Lane.next Q u w) ++ [⟨w.a,gb,w.mass Q,0,0,0⟩]) w.a (Gb+gb)
        (Lb+Q*w.T*v) (Mb+w.mass Q) (by omega) (by
      intro r h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨r,h',rfl⟩ := List.mem_map.mp h
        obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hr r h'
        have := gle r.e
        have := lle r h'
        simp only [Lane.Fits,Lane.next]
        omega
      · rw [List.mem_singleton.mp h]
        simp only [Lane.Fits]
        omega) (by
      rw [psh _ _ rfl,psh _ _ rfl,psh _ _ rfl,psh _ _ rfl,psh _ _ rfl,psh _ _ rfl,psh _ _ rfl,
        psh _ _ rfl,List.length_append,hlen,List.length_singleton,mul_add _ rs.length,mul_one]
      rw [pk_mul,pk_add,pk_add,pk_add] at h5
      simpa only [zero_mul,add_zero,one_mul,Lane.next] using h5)
    constructor
    · intro r hr'
      rw [pk_mul,pk_mul,pk_mul,pk_add,
        sat_ok (fun r _ => by have := gle r.e; omega)
          (fun r h => by have := lle r h; omega),
        sat_ok (fun r h => by obtain ⟨_,_,h3,_⟩ := hr r h; omega)
          (fun r h => by have := hU _ (hr r h).2.2.2.1; omega),
        pk_add,pk_add,pk_add] at h4
      have h := leq_ok
        (fun r h => by
          obtain ⟨_,_,h3,_,h5,_⟩ := hr r h
          have := gle r.e
          omega)
        (fun r h => by
          obtain ⟨_,_,_,_,_,h6,h7⟩ := hr r h
          have := hU _ h7
          omega) h4 r hr'
      have h' := H.1 (r.next Q u w) (List.mem_append_left _ (List.mem_map_of_mem hr'))
      simp only [Lane.run,Tile.run,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨?_,h'⟩
      rw [mul_comm w.U r.lm,mul_comm w.U r.m,pos]
      simpa only [one_mul] using h
    · have h' := H.1 ⟨w.a,gb,w.mass Q,0,0,0⟩ (List.mem_append_right _ (List.mem_singleton_self _))
      simp only [slow,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨hMU,?_⟩,H.2⟩
      have he : w.pos Q w.a u = fun t => gb - t*w.mass Q := by
        funext t
        rw [pos,hgain,loss,show w.a-(w.a+w.width) = 0 by omega]
        simp [hgb]
      rw [he]
      exact h'

variable {Q u U₀ b : ℕ} {ws : List Tile}

theorem slow_of_check (ok : check Q u U₀ ws = true) : slow Q u U₀ ws = true :=
  (go_ok ws [] Q 0 0 0 le_rfl (by simp) ok).2

lemma check_ok (ok : check Q u U₀ ws = true) :
    ZRow.check Q u U₀ (ws.map row) = true := by
  replace ok := slow_of_check ok
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [slow,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,ZRow.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨by simpa [row] using ok.1.1,?_⟩,ih ok.2⟩
    have h := run_ok (last := fun t => max 0 (w.row.inc Q w.a u t))
      (fun t => (pos_eq w Q w.a u t).symm) (y := 0) (by simp) ok.1.2
    simpa [row] using h

theorem accept (ok : check Q u U₀ ws = true)
    (tail : run Q u U₀ b (fun _ => 0) 0 0 0 ws = true) :
    ZRow.accept Q u U₀ b (ws.map row) = true := by
  rw [ZRow.accept,Bool.and_eq_true]
  have h := run_ok (last := fun _ => 0) (by simp) (y := 0) (by simp) tail
  exact ⟨check_ok ok,by simpa using h⟩

end Tile
end TwoColours.Zero
