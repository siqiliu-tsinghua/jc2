module

public import J2.SexticClock.Check
public import J2.DoubleSeven.Pair

/-! # Eliminate the last branch at degree 288 -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {J a b c u w z : K} {f : K[X]}

theorem three (h : Three P Q R f J a b c u w) : False := by
  obtain ⟨M,hm⟩ := h.toTwin.factor
  obtain ⟨D,hD⟩ := Good.over_prime K TwoTwentyEight.ClockSystem.split_prime
  obtain ⟨i,x,hb,hr⟩ := boundary D h hm
  obtain ⟨T,ht,he⟩ := Sextic.reduce hm h.toTwin
  obtain ⟨A,B,o⟩ := normalize hm hb ht he
  exact incompatible o hr

theorem twin (h : Twin P Q R f J) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h.triple
  exact three g

theorem twentyNinth (g : Branch P Q H z 96 2 3 76 20 4 1 4 3 7) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := Twin.input g
  exact twin h

end J2.SexticClock
