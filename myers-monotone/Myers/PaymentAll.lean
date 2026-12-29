module

public import Myers.PaymentDispatch
public import Myers.PaymentTwo
public import Myers.PaymentRun3
public import Myers.PaymentRun4
public import Myers.PaymentRun5
public import Myers.PaymentRun6
public import Myers.PaymentRun7
public import Myers.PaymentRun9

@[expose] public section


namespace Myers.Payment

theorem paymentChecks : ∀ h B, (h,B) ∈ Word.cases5 → h ≠ 1 →
    Word.search h B (Word.maxSize h) h (terminal h) = true :=
  dispatch check_two check_3 check_4 check_5 check_6 check_7 check_9

end Myers.Payment
