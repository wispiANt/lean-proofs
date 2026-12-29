module

public import Myers

public section

namespace Myers

/-- Myers' Conjecture 2, including attainment. -/
theorem myers : Statement :=
  final_reduction lower_three Payment.local_large Payment.paymentChecks
    (fun o s h hr => Rect.finite (K7.formula o s h) hr) K7.Limit.asymptotic

end Myers
