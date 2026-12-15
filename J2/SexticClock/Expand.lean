module

public import J2.SexticClock.Entries

/-! # Expand the differential equation using the square of the span derivative -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] {A B L M P Q T f₀ : K[X]}
    {x a b c d e f g h u v w r s t j z : K} {n : ℕ}
open TwoTwentyEight hiding Twin

set_option maxHeartbeats 2400000 in
theorem expand_clock (x a b c d e f g h : K) :
    clock (sextic x a b c) (septic d e f g h) = 17+span K*entries x a b c d e f g h := by
  simp only [clock,sextic,septic,derivative_mul,derivative_pow,derivative_one,
    derivative_C,derivative_span,derivative_V,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    entries,slot,map_add,map_mul,map_zero,map_ofNat,zero_mul,mul_zero,zero_add,add_zero]
  linear_combination
    (17+(13*C f+16*C x)*span K+(15*C a+12*C f*C x+9*C g)*span K^2+(11*C a*C f+14*C b+8*C g*C x+5*C h)*span K^3+
        (7*C a*C g+10*C b*C f+7*C c*C d+4*C h*C x)*span K^4+(3*C a*C h+6*C b*C g+3*C c*C e)*span K^5+2*C b*C h*span K^6+
        V K*(15*C c*span K^2+11*C c*C f*span K^3+7*C c*C g*span K^4+3*C c*C h*span K^5))*square_V K

theorem to_equations [CharZero K] (o : Normal x A B) :
    ∃ a b c d e f g h, Equations x a b c d e f g h := by
  obtain ⟨a,b,c,d,e,f,g,h,he⟩ := o.form
  rw [expand_clock,add_eq_left] at he
  exact ⟨a,b,c,d,e,f,g,h,read_entries ((mul_eq_zero.mp he).resolve_left span_monic.ne_zero)⟩

end J2.SexticClock
