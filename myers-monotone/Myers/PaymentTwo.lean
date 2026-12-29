module

public import Myers.WordJoin
public import Myers.PaymentTwoA
public import Myers.PaymentTwoB
public import Myers.PaymentTwoC
public import Myers.PaymentTwoD
public import Myers.PaymentTwoE
public import Myers.PaymentTwoF
public import Myers.PaymentTwoG
public import Myers.PaymentTwoH
public import Myers.PaymentTwoI
public import Myers.PaymentTwoJ

@[expose] public section

namespace Myers.Payment

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem check_two : Word.search 2 2 (Word.maxSize 2) 2 (terminal 2) = true := by
  apply Group.start
  · decide +kernel
  · have ab := Group.append (Group.mk two_A) (Group.mk two_B)
    have cd := Group.append (Group.mk two_C) (Group.mk two_D)
    have ef := Group.append (Group.mk two_E) (Group.mk two_F)
    have gh := Group.append (Group.mk two_G) (Group.mk two_H)
    have ij := Group.append (Group.mk two_I) (Group.mk two_J)
    have all := Group.append (Group.append ab cd) (Group.append (Group.append ef gh) ij)
    exact all

end Myers.Payment
