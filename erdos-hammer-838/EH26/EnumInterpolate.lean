module

public import EH26.EnumMinimum

/-! Kronecker search in Newton form. At sample c only signed divisors of
the input value are needed. At later samples subtract the chosen value
and divide by X-c. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

def sec (c : Int) : Z → Z
  | [] => []
  | [_] => []
  | _::b::p => eval (b::p) c :: sec c (b::p)

theorem sec_len (c : Int) (q : Z) : (sec c q).length ≤ q.length - 1 := by
  induction q with
  | nil => simp [sec]
  | cons a q ih =>
    cases q with
    | nil => simp [sec]
    | cons b p => rw [sec,List.length_cons]; simp only [List.length_cons] at *; omega

theorem sec_cons (c a : Int) (q : Z) (x : R) :
    val (sec c (a::q)) x = cast (eval q c) + x * val (sec c q) x := by
  cases q with
  | nil => simp [sec,eval,Semiring.mul_zero,Semiring.add_zero]
  | cons => rfl

theorem sec_val (c : Int) (q : Z) (x : R) :
    val q x = cast (eval q c) + (x - cast c) * val (sec c q) x := by
  induction q with
  | nil => simp [sec,eval,Semiring.mul_zero,Semiring.add_zero]
  | cons a p ih =>
    rw [cons,eval,cast_add,cast_mul,sec_cons]
    grind

theorem at_sec (c : Int) (q : Z) (d : Int) (lt : c < d) :
    (eval q d - eval q c) / (d-c) = eval (sec c q) d := by
  have h := sec_val c q (cast d)
  rw [at_int,at_int] at h
  have e : eval q d - eval q c = (d-c) * eval (sec c q) d := by
    apply cast_inj
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,cast_add,cast_neg,cast_mul,cast_add,cast_neg]
    grind
  rw [e,Int.mul_ediv_cancel_left _ (by omega)]

def lift (c b : Int) (r : Z) := zadd (b::r) (zscale (-c) r)

def interpolate (options : Int → List Int) (c : Int) : Nat → List Z
  | 0 => [[]]
  | n+1 => (options c).flatMap fun b =>
      (interpolate (fun d => (options d).map (fun v => (v-b)/(d-c))) (c+1) n).map (lift c b)

theorem interpolate_len (options : Int → List Int) (c : Int) (n : Nat) :
    ∀ q ∈ interpolate options c n, q.length = n := by
  induction n generalizing c options with
  | zero => simp [interpolate]
  | succ n ih =>
    intro q h
    rw [interpolate] at h
    obtain ⟨b,_,t⟩ := List.mem_flatMap.mp h
    obtain ⟨s,g,rfl⟩ := List.mem_map.mp t
    rw [lift,add_length,List.length_cons,scale_length,ih _ _ s g]
    omega

theorem interpolate_covers (options : Int → List Int) (c : Int) (n : Nat) (q : Z)
    (hq : q.length ≤ n) (samples : ∀ j : Nat, j < n → eval q (c+j) ∈ options (c+j)) :
    ∃ p ∈ interpolate options c n, polynomial p = polynomial q := by
  induction n generalizing options c q with
  | zero =>
    have : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst q; exact ⟨[],List.mem_cons_self,rfl⟩
  | succ n ih =>
    let b := eval q c
    let next (d : Int) := (options d).map (fun v => (v-b)/(d-c))
    obtain ⟨p,e,t⟩ := ih next (c+1) (sec c q) (by have := sec_len c q; omega)
      (fun j lt => by
        have l := samples (j+1) (by omega)
        rw [show c + ((j+1:Nat):Int) = c+1+j by omega] at l
        exact List.mem_map.mpr ⟨_,l,at_sec c q _ (by omega)⟩)
    rw [interpolate]
    refine ⟨lift c b p,List.mem_flatMap.mpr ⟨b,by simpa [b] using samples 0 (by omega),List.mem_map.mpr
      ⟨p,e,rfl⟩⟩,P.ext (fun x => ?_)⟩
    change val (lift c b p) x = val q x
    have u : val p x = val (sec c q) x := congrArg (fun f : P R => f x) t
    rw [lift,add_val,cons,scale_val,cast_neg,u,sec_val c q x]
    unfold b
    grind

def divisors (v : Int) :=
  (Stages.int.atStage v.natAbs).filter fun a => decide (a ∣ v)

theorem mem_divisors {a v : Int} (h : a ∣ v) (z : v ≠ 0) : a ∈ divisors v := by
  have k := Nat.le_of_dvd (Int.natAbs_pos.mpr z) (Int.natAbs_dvd_natAbs.mpr h)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  change a ∈ (List.range (v.natAbs+1)).map Int.ofNat ++ (List.range v.natAbs).map Int.negSucc
  rw [List.mem_append]
  cases a with
  | ofNat n => change n ≤ v.natAbs at k; exact .inl (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)
  | negSucc n => simp only [Int.natAbs_negSucc] at k; exact .inr (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)

theorem cast_lt {a b : Int} (e : a < b) : cast a < cast b :=
  (lt_rat (a:Rat) (b:Rat)).mpr (Rat.intCast_lt_intCast.mpr e)

theorem avoid (p : Z) (h : polynomial p ≠ 0) : ∃ c : Int, ∀ d ≥ c, eval p d ≠ 0 := by
  obtain ⟨a,m⟩ := P.above (polynomial p).roots
  obtain ⟨_,q,_,u⟩ := bounds a
  obtain ⟨n,v⟩ := arch q
  have w : a < cast n := lt_trans u ((lt_rat q (n:Rat)).mpr v)
  refine ⟨n,fun d l z => ?_⟩
  have y : val p (cast d) = 0 := by rw [at_int,z,cast_zero]
  have r := m _ ((P.mem _ _).mpr ⟨h,y⟩)
  by_cases e : d = n
  · subst d; grind
  · have := cast_lt (a:=n) (b:=d) (by omega); grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
