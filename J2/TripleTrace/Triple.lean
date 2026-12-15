module

public import J2.TripleTrace.Cubic
public import J2.OneFifty.Terminal
public import J2.Poles.PairedValue

/-! # Reading both powers at a terminal triple point -/

@[expose] public section
noncomputable section
namespace J2.TripleTrace
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}

theorem triple (h : Chart (center z P) (center z Q) 3 4 D c 3)
    (hp : border P = f^3) (hq : border Q = f^4) (hJ : J ≠ 0)
    (hj : localJac (↑(3*D:ℕ)) (↑(4*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^(7*D-c))
    (hc : i.Coprime 4) (hd : 4*D = 3*i+1) (he : 7*D-c = 5*i)
    (hs : Sieve.children 3 4 D c 3 (Sieve.survives 3 4 3) = false)
    (hn : 45*i+1 ≤ 4*N) (hf : f = (X-C z)^3*g) (hu : g.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 9 N i v)
    (hw : Value (center z P) ((center z Q)^3) 9 N (7*i) w) :
    Law J v w := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := i) (b := 4) hs hc (by omega)
  have ht := t.endForm h' path hp hq hj hf (d := 1) (by omega) (by decide) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  obtain ⟨R,hr,hr',hR⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second (by omega) (by omega) ht.da
  obtain ⟨S,hs,hs',hS⟩ := (hw.power_shifts (by decide) path).power_leading (by decide)
    t.ap t.bp t.first t.second (by omega) (by omega) ht.da
  exact terminal ht hu hJ hr hr' hR hs hs' hS

end J2.TripleTrace
