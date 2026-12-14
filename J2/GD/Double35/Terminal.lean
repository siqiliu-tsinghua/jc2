module

public import J2.GD.Double35.Law
public import J2.Residue.CarryPowers
public import J2.OneThirtyTwo.Terminal
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # Swapped cubic amplitudes at double points on the three-step grid -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {f g : Polynomial K} {J z v : K} {D c B a N i : ℕ}

/-- The same amplitude law applies at all terminal slopes a/3
with 3D−2a = 1, independently of the other roots on the column. -/
theorem terminal (h : Face 3 5 D c B P Q f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g) (hv : Value (center z Q) (center z (P^3)) 10 N i v)
    (hh : D < c*2) (hs : Sieve.children 3 5 D c 2 (Sieve.survives 3 5 2) = false)
    (ha : a.Coprime 3) (he : 8*D-c = 5*a) (hd : 3*D = a*2+1)
    (hi : i = 3*a) (hn : a*28+1 ≤ 3*N) : Law J (g.eval z) v := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz hh).forced hs ha (by omega)
  have he' := t.endForm h' path h.first h.second (h.centered z) hf hd (by decide) (by omega)
  have ht : Value (center z Q) (x K^0*(center z P)^3) 10 N i v := by
    simpa only [pow_zero,one_mul,map_pow] using hv
  have hw := ht.swapped_power (by decide) path
  rw [pow_zero,one_mul] at hw
  obtain ⟨T,hT,hr,hdiv⟩ := hw.leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 3) (by omega) (by omega) he'.db
  rw [t.first.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he'
  exact law he' h.jn hT hr hdiv

end J2.GD.Double35
