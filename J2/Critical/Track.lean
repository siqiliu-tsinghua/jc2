module

public import J2.Critical.Product
public import J2.Residue.Terminal

/-! # Polynomial graphs through a simple root -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {R : Subalgebra ℤ K} {c a b d t : K} {i j k n m : ℕ}
    {f g h : K[X]} {F G H : (ResidueField O)[X]}
variable {P Q L A B : Plane K} {U V : Plane (ResidueField O)}

/-- Restriction to the polynomial graph y = f(x). -/
def track {S : Type*} [CommRing S] (f : S[X]) : Plane S →ₐ[S] S[X] :=
  MvPolynomial.aeval fun j : Fin 2 => if j = 0 then X else f

section
variable {S T : Type*} [CommRing S] [CommRing T] (v : S[X])

@[simp] theorem track_x : track v (x S) = X := by simp [track,x]
@[simp] theorem track_y : track v (y S) = v := by simp [track,y]
@[simp] theorem track_C (s : S) : track v (MvPolynomial.C s) = C s := MvPolynomial.aeval_C _ _

theorem track_map (φ : S →+* T) (E : Plane S) :
    (track v E).map φ = track (v.map φ) (MvPolynomial.map φ E) := by
  induction E using MvPolynomial.induction_on with
  | C s => simp
  | add p q hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq,map_add]
  | mul_X p j ih =>
    rw [map_mul,map_mul,Polynomial.map_mul,ih,MvPolynomial.map_X,map_mul]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · simp only [← show x S = MvPolynomial.X 0 from rfl,
        ← show x T = MvPolynomial.X 0 from rfl,track_x,map_X]
    simp only [← show y S = MvPolynomial.X 1 from rfl,
      ← show y T = MvPolynomial.X 1 from rfl,track_y]
end

theorem track_red (hp : RedPlane O P U) (hf : RedPoly O f F) :
    RedPoly O (track f P) (track F U) := by
  obtain ⟨E,rfl,rfl⟩ := hp
  obtain ⟨g,rfl,rfl⟩ := hf
  exact ⟨track g E,track_map ..,track_map ..⟩

theorem track_zero (f : K[X]) (P : Plane K) :
    (track f P).eval 0 = (border P).eval (f.eval 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,eval_add,eval_add,hp,hq]
  | mul_X p j ih =>
    rw [map_mul,map_mul,eval_mul,eval_mul,ih]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · change _ * (track f (x K)).eval 0 = _ * (border (x K)).eval _
      simp
    change _ * (track f (y K)).eval 0 = _ * (border (y K)).eval _
    simp

/-- The divided difference specializes to the ordinary derivative. -/
theorem slope (P : Plane K) (hf : f.eval 0 = a) (hg : g.eval 0 = a) :
    ∃ D : K[X], track f P-track g P = (f-g)*D ∧
      D.eval 0 = (derivative (border P)).eval a := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨D,hd,hd'⟩ := hp
    obtain ⟨E,he,he'⟩ := hq
    exact ⟨D+E,by rw [map_add,map_add,mul_add,← hd,← he]; ring,by
      rw [eval_add,map_add,map_add,eval_add,hd',he']⟩
  | mul_X p j ih =>
    obtain ⟨D,hd,hd'⟩ := ih
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · change ∃ D, track f (p*x K)-track g (p*x K) = _ ∧ _ = (derivative (border (p*x K))).eval a
      refine ⟨D*X,?_,by simp⟩
      rw [map_mul,map_mul,track_x,track_x,← sub_mul,hd,mul_assoc]
    change ∃ D, track f (p*y K)-track g (p*y K) = _ ∧ _ = (derivative (border (p*y K))).eval a
    refine ⟨D*f+track g p,?_,?_⟩
    · rw [map_mul,map_mul,track_y,track_y,mul_add,← mul_assoc,← hd]; ring
    simp only [eval_add,eval_mul,hd',hf,track_zero,hg,map_mul,border_y,derivative_mul,
      derivative_X,eval_X,mul_one]

end J2.Critical
