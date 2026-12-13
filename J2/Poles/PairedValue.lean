module

public import J2.Poles.TriplePair
public import J2.Residue.Two

/-! # Two residues transported to a common terminal triple -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {z J v w : K} {f g : Polynomial K} {D c N i : ℕ}

theorem paired_value (h : Chart (center z P) (center z Q) 3 4 D c 3)
    (hp : border P = f^3) (hq : border Q = f^4)
    (hj : localJac (↑(3*D:ℕ)) (↑(4*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^(7*D-c))
    (hc : i.Coprime 4) (hd : 4*D = 3*i+1) (he : 7*D-c = 5*i)
    (hs : Sieve.children 3 4 D c 3 (Sieve.survives 3 4 3) = false)
    (hn : 39*i+1 ≤ 4*N) (hf : f = (X-C z)^3*g) (hu : g.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 9 N i v)
    (hw : Value (center z Q) ((center z P)^3) 12 N (4*i) w) :
    TwinLaw J v w := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := i) (b := 4) hs hc (by omega)
  have ht := t.endForm h' path hp hq hj hf (d := 1) (by omega) (by decide) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  obtain ⟨R,hr,hr',hR⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second (by omega) (by omega) ht.da
  have h₃ : Bound (inward i 4) (U^3) (-((i:ℤ)*↑(27:ℕ))) := by
    convert t.first.pow 3 using 1
    push_cast
    ring
  obtain ⟨S,hs,hs',hS⟩ := (hw.power_path (by decide) path).leading (by decide)
    t.ap t.bp t.second h₃ (by omega) (by omega) ht.db
  have hpow : initialCol (U^3) i 4 27 = (initialCol U i 4 (3*3))^3 := by
    unfold initialCol
    rw [show -((i:ℤ)*↑(27:ℕ)) = ↑(3:ℕ)* -((i:ℤ)*↑(3*3:ℕ)) by push_cast; ring,
      t.first.reindex_pow,map_pow]
  rw [hpow] at hS
  exact Triple.paired ht hu hr hr' hR hs hs' hS

end J2.Poles
