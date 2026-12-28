module

public import TransferScan
public import Lanes

@[expose] public section

/-! Every endpoint n of a transfer test scans the cells 0,...,n with its own
price K. The scans differ only in K, so they run together, one lane per
endpoint. An endpoint leaves the state as soon as its scan is complete. -/
namespace TwoColours.Cells.Scan
open Reduced Lanes

/-- Bits of a lane, without the guard bit. All sizes are checked. -/
def bits : ℕ := 159
/-- Prices are truncated to 100 bits here. The test of an endpoint confirms
that its truncated price is still an upper bound. -/
def cut (x : ℕ) : ℕ := Nat.land x (Nat.sub (Nat.pow 2 100) 1)

lemma cut_lt (x : ℕ) : cut x < 2^100 := by
  change x &&& (2^100-1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

/-- The common denominator of all prices. -/
def price (k : ℕ) : Fr := ⟨k,Nat.pow 2 64,Nat.pow_pos (by decide)⟩

def pack (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i => Nat.add (f i) (Nat.shiftLeft (pack f m (Nat.succ i)) (Nat.succ bits))

lemma pack_eq (f : ℕ → ℕ) (m : ℕ) : ∀ i, pack f m i = pk bits f (List.range' i m) := by
  induction m with
  | zero => intro; rfl
  | succ m ih =>
    intro i
    rw [pack,ih,List.range'_succ,pk,Nat.add_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,mul_comm]

def low (x : ℕ) : ℕ := Nat.land x (Nat.sub (Nat.pow 2 (Nat.succ bits)) 1)
def drop (x : ℕ) : ℕ := Nat.shiftRight x (Nat.succ bits)

lemma low_pk {f : ℕ → ℕ} {i : ℕ} {l : List ℕ} (h : f i < 2^bits) : low (pk bits f (i::l)) = f i := by
  have hp : f i < 2^(bits+1) := h.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  change _ &&& (2^(bits+1)-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,pk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]

lemma drop_pk {f : ℕ → ℕ} {i : ℕ} {l : List ℕ} (h : f i ≤ 2^bits) :
    drop (pk bits f (i::l)) = pk bits f l := by
  have hp : f i < 2^(bits+1) := h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  change _ >>> (bits+1) = _
  rw [Nat.shiftRight_eq_div_pow,pk,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hp,zero_add]

def lanes (a : ℕ → Mass) (acc : ℕ → ℕ → ℕ → Bool) : ℕ → (i s k h o B : ℕ) → Bool
  | 0, _, _, _, _, _, _ => true
  | m+1, i, s, k, h, o, B =>
    (fun B' q => acc i (low k) (low s) &&
      (Nat.ble (Nat.succ B') (Nat.pow 2 bits) && (Nat.ble q (Nat.pow 2 bits) &&
      lanes a acc m (Nat.succ i)
        (drop (sat bits h (Nat.add s (Nat.mul k (a i).gain)) (Nat.mul o q)))
        (drop k) (drop h) (drop o) B')))
      (Nat.add B (Nat.mul (Nat.pow 2 100) (a i).gain)) (Nat.mul (Nat.pow 2 64) (a i).loss)

private lemma lanes_ok {a : ℕ → Mass} {acc : ℕ → ℕ → ℕ → Bool} {K : ℕ → ℕ}
    (hK : ∀ n, K n < 2^100) (m : ℕ) : ∀ (i B : ℕ), B < 2^bits →
    (∀ n ∈ List.range' i m, run (price (K n)) a i ≤ B) →
    lanes a acc m i (pk bits (fun n => run (price (K n)) a i) (List.range' i m))
      (pk bits K (List.range' i m)) (pk bits (fun _ => 2^bits) (List.range' i m))
      (pk bits (fun _ => 1) (List.range' i m)) B = true →
    ∀ n ∈ List.range' i m, acc n (K n) (run (price (K n)) a n) = true := by
  have hb : 2^100 < 2^bits := by decide +kernel
  induction m with
  | zero => intro i B _ _ _ n hn; simp at hn
  | succ m ih =>
    intro i B hB hr ok n hn
    simp only [lanes,Bool.and_eq_true,Nat.ble_eq] at ok
    obtain ⟨ha,h1,h2,h3⟩ := ok
    have hi : i ∈ List.range' i (m+1) := by simp
    rw [List.range'_succ,low_pk ((hK i).trans hb),low_pk (f := fun n => run (price (K n)) a i)
      ((hr i hi).trans_lt hB)] at ha
    rw [List.range'_succ,List.mem_cons] at hn
    rcases hn with rfl|hn
    · exact ha
    have hs (n) (hn : n ∈ List.range' i (m+1)) :
        run (price (K n)) a i+K n*(a i).gain ≤ B+2^100*(a i).gain :=
      add_le_add (hr n hn) (Nat.mul_le_mul_right _ (hK n).le)
    have h1' : B+2^100*(a i).gain < 2^bits := h1
    have h2' : 2^64*(a i).loss ≤ 2^bits := h2
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,pk_mul,pk_mul,pk_add,
      sat_ok (fun n hn => (hs n hn).trans_lt h1')
        (fun n _ => by rw [one_mul]; exact h2)] at h3
    have e (n) : run (price (K n)) a i+K n*(a i).gain-1*(Nat.mul (Nat.pow 2 64) (a i).loss) =
        run (price (K n)) a (i+1) := by rw [one_mul]; rfl
    rw [pk_congr (fun n _ => e n)] at h3
    have hs' (n) (hn : n ∈ List.range' i (m+1)) :
        run (price (K n)) a (i+1) ≤ B+2^100*(a i).gain := by
      rw [← e]; exact (Nat.sub_le _ _).trans (hs n hn)
    have h4 : 1 ≤ 2^bits := Nat.one_le_two_pow
    rw [List.range'_succ,drop_pk (f := fun n => run (price (K n)) a (i+1)) ((hs' i hi).trans h1'.le),drop_pk ((hK i).trans hb).le,
      drop_pk (f := fun _ => 2^bits) le_rfl,drop_pk (f := fun _ => 1) h4] at h3
    refine ih (i+1) _ h1' (fun n hn => hs' n ?_) h3 n hn
    rw [List.range'_succ]
    exact List.mem_cons_of_mem _ hn

/-- The test of one endpoint, given its price and its scan. -/
def last (scale : ℕ) (K Z U : Fr) (v : Mass) (xs : List (Fr × Fr)) (k s : ℕ) : Bool :=
  Nat.ble (Nat.mul K.num (Nat.pow 2 64)) (Nat.mul k K.den) &&
  (fun q => cond (Nat.beq q 0) true
    ((fun b => Nat.ble (Nat.mul q b.den) (Nat.mul b.num (Nat.mul (Nat.pow 2 64) scale)))
      (Z.mul (U.mul (Quad.amount (Fr.nat 0) xs)))))
    (Nat.add s (Nat.sub (Nat.mul k v.gain) (Nat.mul (Nat.pow 2 64) v.loss)))

def all (scale count : ℕ) (K Z U : ℕ → Fr) (a : ℕ → Mass) (xs : ℕ → List (Fr × Fr)) : Bool :=
  (fun o => lanes a (fun i => last scale (K i) (Z i) (U i) (a i) (xs i)) count 0 0
    (pack (fun i => cut (Nat.succ (Nat.div (Nat.shiftLeft (K i).num 64) (K i).den))) count 0)
    (Nat.shiftLeft o bits) o 0) (pack (fun _ => 1) count 0)

theorem all_ok {scale count : ℕ} {K Z U : ℕ → Fr} {a : ℕ → Mass} {xs : ℕ → List (Fr × Fr)}
    (ok : all scale count K Z U a xs = true) (n : ℕ) (hn : n < count) :
    ∃ K' : Fr, (K n).val ≤ K'.val ∧ accept scale K' (Z n) (U n) a n (xs n) = true := by
  let f := fun i => cut (Nat.succ (Nat.div (Nat.shiftLeft (K i).num 64) (K i).den))
  have h := lanes_ok (K := f) (a := a)
    (acc := fun i => last scale (K i) (Z i) (U i) (a i) (xs i)) (fun _ => cut_lt _)
    count 0 0 (by positivity) (by simp [run]) (by
      have h0 : pk bits (fun n => run (price (f n)) a 0) (List.range' 0 count) = 0 := by
        have h (l : List ℕ) : pk bits (fun n => run (price (f n)) a 0) l = 0 := by
          induction l with
          | nil => rfl
          | cons x l ih => rw [pk,ih]; rfl
        exact h _
      have h1 : pk bits (fun _ => 2^bits) (List.range' 0 count) =
          Nat.shiftLeft (pack (fun _ => 1) count 0) bits := by
        rw [Nat.shiftLeft_eq',Nat.shiftLeft_eq,pack_eq,pk_mul]
        exact pk_congr fun _ _ => (one_mul _).symm
      rw [h0,h1,← pack_eq,← pack_eq]
      exact ok) n (by simpa using hn)
  simp only [last,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨hk,hb⟩ := h
  refine ⟨price (f n),(Fr.vle _ _).mp ((Fr.le_iff _ _).mpr hk),?_⟩
  rw [accept,decide_eq_true_eq]
  have he : Nat.add (run (price (f n)) a n)
      (Nat.sub (Nat.mul (f n) (a n).gain) (Nat.mul (Nat.pow 2 64) (a n).loss)) =
      need (price (f n)) a n := by
    rw [need,step,zero_add]; rfl
  rw [he] at hb
  cases hq : Nat.beq (need (price (f n)) a n) 0 with
  | true => rw [Nat.eq_of_beq_eq_true hq,zero_mul]; exact Nat.zero_le _
  | false => rw [hq] at hb; exact Nat.le_of_ble_eq_true hb

end TwoColours.Cells.Scan
