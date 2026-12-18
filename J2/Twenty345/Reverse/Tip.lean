module

public import J2.Twenty345.Reverse.Pair
public import J2.Residue.ReadZoom
public import J2.Residue.Equality

/-! # Extra divisibility from the numerator at a regular endpoint -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}

namespace Bud
omit [CharZero K] [IsAlgClosed K]
theorem push_eq (o : Bud K) (P : Plane K) : o.push P =
    subst (x K) (shiftY 4 o.g) (subst (x K) (shiftY 3 o.s)
    (subst (x K) (shiftY 2 o.e) (subst (x K) (shiftY 1 o.b) (center o.d P)))) := by
  simp only [push,row,center,shiftY,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,map_pow]
  congr 2
  ring

theorem value (h : Value (center o.d U) (center o.d V) 20 N i v) :
    Value (o.push U) (o.push V) 20 N i v := by
  rw [push_eq,push_eq]
  exact (((h.shift (by decide) (by decide : 0 < 1) o.b).shift (by decide)
    (by decide : 0 < 2) o.e).shift (by decide) (by decide : 0 < 3) o.s).shift
      (by decide) (by decide : 0 < 4) o.g

theorem source (o : Bud K) (h : Source U V 100 690 (-5)) : Source (o.push U) (o.push V) 100 690 (-5) := by
  rw [push_eq,push_eq]
  exact ((((h.centered o.d).shear 1 o.b).shear 2 o.e).shear 3 o.s).shear 4 o.g
end Bud

omit [IsAlgClosed K] in
theorem endpoint (hs : Source U V 100 690 (-5)) (hu : x K^100 ∣ o.endAt U)
    (hg : x K^n ∣ o.endAt G)
    (h : Value (center o.d U) (center o.d (G*V)) 20 N i v)
    (hv : v ≠ 0) (hn : 100+(n+690) ≤ N) : 595+n ≤ i := by
  have hh := Bud.value (o := o) h
  have hp : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) (o.push U) (-((↑(5:ℕ):ℤ)*↑(20:ℕ))) :=
    deep_of_zoom (l := 5) (E := 100) (by rwa [Bud.end_eq])
  have hs' := (o.source hs).change (by decide) (by decide : 5*20 ≤ 1*100) hp
  have hp' : x K^690 ∣ o.endAt V := by
    obtain ⟨B,S,t,he,_⟩ := hh
    have hz := t.zoom (by decide) he (by decide : 0 < 5) (by decide : 0 < 1)
      hp (l := 1) (by omega)
    rw [← Bud.end_eq]
    exact hs'.single.regular (by decide) (hz.degree (by decide) (by decide))
  have hx := hh.zoom_min hv (by decide) (by decide : 0 < 5) (by decide : 0 < 1)
    hp (n := n+690) (by rw [Bud.end_eq,map_mul,pow_add]; exact mul_dvd_mul hg hp') (by omega)
  omega

omit [IsAlgClosed K] in
theorem both (hs : Source U V 100 690 (-5)) (ho : Pair U o)
    (hg : x K^n ∣ o.endAt G) (hg' : x K^n ∣ o.other.endAt G)
    (h : AtIndex U (G*V) 40 N i v) (hv : v ≠ 0) (hi : i < N) (hn : 100+(n+690) ≤ N) :
    595+n ≤ i := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split (k := 20) (l := 20) (by decide) (by decide)
    hi (one_ne_zero : (1:K) ≠ 0) (neg_ne_self.mpr ho.nz).symm (by rw [map_one,one_mul];exact ho.factors)
  by_cases he : a = 0
  · exact endpoint hs ho.second hg' hb (by simpa [he] using hv) hn
  exact endpoint hs ho.first hg ha he hn

end J2.Twenty345.Reverse
