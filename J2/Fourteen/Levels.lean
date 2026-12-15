module

public import J2.Fourteen.Integral
public import J2.Fourteen.Fourth
public import J2.LogBlock.Order

/-! # The third and fourth coefficient on any common scale -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing Good LogBlock

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable [CharP (ResidueField O) 5]

theorem Setup.third_level (s : Setup O) (r : Gauge O n) (hi : i*5 = n) :
    LogBlock.Level (r.π^i) (s.w.coeff 3) := by
  obtain ⟨_,d,hd,he⟩ := s.stem.depth red s.mark
  exact r.order (LogBlock.Level.of_unit hd he) (by decide) hi

theorem Setup.fourth_bound (s : Setup O) (r : Gauge O n) (hi : i*5 ≤ n) :
    r.π^i ∣ s.w.coeff 4 := by
  obtain ⟨d,_,he⟩ := s.stem.fourth_depth red
  exact r.bound (m:=5) ⟨d,he⟩ (by decide) hi

theorem Setup.fourth_level (s : Setup O) (r : Gauge O n) (hi : i*5 = n)
    (hf : ExactFourth (s.f.map red)) : LogBlock.Level (r.π^i) (s.w.coeff 4) := by
  obtain ⟨d,hd,he⟩ := s.stem.fourth_depth red
  exact r.order (LogBlock.Level.of_unit (hd hf) he) (by decide) hi

theorem Setup.fifth (s : Setup O) : red (s.w.coeff 5) ≠ 0 :=
  (s.stem.depth red s.mark).1

section
variable {R : Type*} [CommRing R] {x y : R}

def shorten (x : R) (h : i ≤ j) : LogBlock.Cut x j →+* LogBlock.Cut x i :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h))

@[simp] theorem shorten_apply (h : i ≤ j) : shorten x h (proj x j y) = proj x i y := rfl

theorem shorten_map (h : i ≤ j) (P : R[X]) :
    (P.map (proj x j)).map (shorten x h) = P.map (proj x i) := by rw [map_map]; rfl

theorem reduce_cut (h : i ≤ j) (hp : proj x j y = 0) : proj x i y = 0 :=
  vanish.mpr ((pow_dvd_pow x h).trans (vanish.mp hp))

end

end J2.Fourteen
