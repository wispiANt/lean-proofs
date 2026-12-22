module

public import EH26.AssembleCatalog

/-! Only the proposed maximum index R is used in the positive menu.
There is no evaluation of cap k or iteration over its global range. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt EH26.Compress EH26.Sweep.Scalar.Field.Uni.R.Enum
open EH26.Geo.Words.Game

def localTest (M : Menu) (z s : Rat) (n p q r t : Nat) :=
  (points M n).any fun w =>
    let S := M.exactS w
    let N := M.exactN w
    decide (s*(p:Rat)*S.d < q ∧ S.p^p ≤ (1/2:Rat)^q ∧
      (t:Rat) < (z*s^2)*(r:Rat)*N.d ∧ (1/2:Rat)^t ≤ N.p^r)

theorem localTest_iff {M : Menu} {B : Rat} (ok : M.Regular B) (z s : Rat) :
    Pays M z s ↔ ∃ n p q r t, 0 < p ∧ 0 < r ∧ localTest M z s n p q r t = true := by
  simp only [localTest,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨w,h,⟨p,q,hp,l,g⟩,r,t,hr,u,v⟩
    obtain ⟨n,f⟩ := points_full ok w h
    exact ⟨n,p,q,r,t,hp,hr,w,f,l,g,u,v⟩
  · rintro ⟨n,p,q,r,t,hp,hr,w,f,l,g,u,v⟩
    exact ⟨w,((points_iff ok n w).mp f).1,⟨p,q,hp,l,g⟩,r,t,hr,u,v⟩

def trial (yes : Test) (z s : Rat) (k R i n p q r t : Nat) :=
  decide (0 < z ∧ 0 < s ∧ 8 ≤ k ∧ 0 < p ∧ 0 < r) && capCheck k R &&
    (slice k R).any fun a =>
      yes a i && (slots a k).any fun js =>
        localTest (Speed.compact ⟨a,js⟩) z s n p q r t

theorem trial_iff (yes : Test) (z : Rat) :
    Bound (Found yes) z ↔ ∃ s k R i n p q r t, trial yes z s k R i n p q r t = true := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨pos,k,b,a,m,⟨small,i,e⟩,w,h,s,sp,l,g⟩
    rw [((Family.all_iff _ _).mp m).1] at small
    obtain ⟨ok,present⟩ := slice_full small
    obtain ⟨js,mem,pay⟩ := compact_price b m (Speed.families_iff.mp small).2.2.2
      (show Price a z s from ⟨w,h,l,g⟩)
    obtain ⟨n,p,q,r,t,hp,hr,v⟩ := (localTest_iff (Speed.reg (valid small mem)) z s).mp pay
    exact ⟨s,k,_,i,n,p,q,r,t,⟨⟨pos,sp,b,hp,hr⟩,ok⟩,a,present,e,js,mem,v⟩
  · rintro ⟨s,k,R,i,n,p,q,r,t,⟨⟨pos,sp,b,hp,hr⟩,ok⟩,a,present,e,js,mem,v⟩
    have m := slice_in ok present
    have hv := valid m mem
    have pay := (localTest_iff (Speed.reg hv) z s).mpr ⟨n,p,q,r,t,hp,hr,v⟩
    obtain ⟨w,f,l,g⟩ := restore hv pay
    have sm : a ∈ Speed.families Speed.screened a.k := by rw [(Speed.families_iff.mp m).1]; exact m
    exact ⟨pos,k,b,a,legal m,⟨sm,i,e⟩,w,f,s,sp,l,g⟩

def probeCode (yes : Test) (z : Rat) (n : Nat) :=
  match Code.Codec.nat.lists.atIndex n with
  | [j,k,R,i,m,p,q,r,t] => trial yes z (Code.Codec.rational.atIndex j) k R i m p q r t
  | _ => false

theorem probeCode_iff (yes : Test) (z : Rat) :
    Bound (Found yes) z ↔ ∃ n, probeCode yes z n = true := by
  rw [trial_iff]
  constructor
  · rintro ⟨s,k,R,i,m,p,q,r,t,h⟩
    obtain ⟨j,rfl⟩ := Code.Codec.rational.full s
    obtain ⟨n,e⟩ := Code.Codec.nat.lists.full [j,k,R,i,m,p,q,r,t]
    exact ⟨n,by rw [probeCode,e]; exact h⟩
  · rintro ⟨n,h⟩
    unfold probeCode at h
    split at h
    · exact ⟨_,_,_,_,_,_,_,_,_,h⟩
    · contradiction

/-- The independent half bound handles large requests immediately. -/
def probe (yes : Test) (z : Rat) (n : Nat) :=
  decide (1/2 < z) || probeCode yes z n

theorem margin {yes : Test} (sound : Sound yes) {z : Rat} {n : Nat} (h : probe yes z n = true) :
    ∃ y < z, ∀ x, Geo.tests.belowSup x → x ≤ y := by
  rcases Bool.or_eq_true _ _ |>.mp h with e|e
  · exact ⟨1/2,of_decide_eq_true e,Geo.halfBound⟩
  have u := ((probeCode_iff yes z).mpr ⟨n,e⟩).mono sound
  obtain ⟨w,b,t⟩ := u.tight
  exact ⟨w,b,t.sound⟩

end EH26.Cofinal
