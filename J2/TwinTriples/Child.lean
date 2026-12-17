module

public import J2.TwinTriples.Angle
public import J2.Poles.Angle
public import J2.PowerTrace.Split
public import J2.OneNinetyTwo.Satellite

/-! # Simultaneous residue extraction at a triple root with a simple neighbour -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {P Q R B U V H : Plane K} {f g l A Z S T : K[X]} {J z a b x y u v : K}

omit [CharZero K] in
theorem square {r s c k m N i : ℕ} (h : Shifts r s c k P Q U V)
    (hv : Value P (Q^2) m N i y) (hm : 0 < m) : Value U (V^2) m N i y := by
  simpa only [pow_one] using h.ratio (p := 1) (q := 2) (v := y) (N := N) (i := i)
    (by simpa using hv) hm

variable [IsAlgClosed K]

/-- Both residues are read on the same terminal form after the same
translations, so the two possible quadratic coefficients stay paired. -/
theorem child (h : Face 5 7 4 3 4 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hx : AtIndex P Q 20 200 9 x) (hy : AtIndex P (Q^2) 20 200 36 y) : Law J x y := by
  obtain ⟨w,hw,hf⟩ := last_linear h.monic h.degree hz
  have hp : border P = C 1*((X-C z)^15*(X-C w)^5) := by
    rw [h.first,hf,mul_pow,← pow_mul,map_one,one_mul]
  have h₁ := hx.only (k := 15) (l := 5) (by decide) (by decide) (by decide)
    one_ne_zero hw hp h.source.single (by decide) (by decide)
  have h₂ := hy.only (k := 15) (l := 5) (by decide) (by decide) (by decide)
    one_ne_zero hw hp (h.source.power 2) (by decide) (by decide)
  rw [map_pow] at h₂
  obtain ⟨U,V,p,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (a := 9) (b := 7) (by decide) rfl
  have ht := t.endForm h' p h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  obtain ⟨S,hs,hx',hs'⟩ := (h₁.shifts (by decide) p).leading (by decide) t.ap t.bp
    t.first t.second rfl (by decide) ht.da
  obtain ⟨T,ht',hy',he⟩ := (square p h₂ (by decide)).leading (by decide) t.ap t.bp
    t.first (t.second.inward_power 2) rfl (by decide) ht.da
  rw [t.second.initial_power] at he
  exact law (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using ht)
    h.jn hs hx' hs' ht' hy' he

end J2.TwinTriples
