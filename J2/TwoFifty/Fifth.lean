module

public import J2.TwoFifty.Fifth.Read
public import J2.TwoFifty.Fifth.PlainRows
public import J2.TwoFifty.Fifth.SplitRows
public import J2.TwoFifty.Fifth.LastRows

/-! # The octuple track at the degree pair (100,250) -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty

theorem fifth {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 50 2 5 40 10 5 1 10 4 8) : False := by
  obtain ⟨s,T,g⟩ := Fifth.actual h
  obtain ⟨A,hA,U,hu⟩ := g.reduce
  cases s with
  | plain => exact Fifth.PlainRows.contradiction hu
  | split => exact Fifth.SplitRows.contradiction hu
  | last => exact Fifth.LastRows.contradiction hu

end J2.TwoFifty
