module

public import J2.OneTwentyFive.Cubic
public import J2.Poles.Forced

/-! # The cubic residue law on every terminal double root of type 3:5 -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {J z v : K} {f g : Polynomial K} {D c N i : ℕ}

private theorem gap {n j : ℕ} (hc : Nat.Coprime i 5) (hj : j ≤ n) (hn : ¬5 ∣ n-j) :
    ¬((5:ℕ):ℤ) ∣ (i:ℤ)*((n:ℤ)-j) := by
  rw [← Nat.cast_sub hj,← Nat.cast_mul,Int.natCast_dvd_natCast]
  exact fun h => hn (hc.symm.dvd_of_dvd_mul_left h)

theorem double_value (h : Chart (center z P) (center z Q) 3 5 D c 2)
    (hp : border P = f^3) (hq : border Q = f^5)
    (hj : localJac (↑(3*D:ℕ)) (↑(5*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^(8*D-c))
    (hc : i.Coprime 5) (hd : 5*D = 2*i+1) (he : 8*D-c = 3*i)
    (hs : Sieve.children 3 5 D c 2 (Sieve.survives 3 5 2) = false)
    (hn : 16*i+1 ≤ 5*N) (hf : f = (X-C z)^2*g) (hu : g.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 6 N i v) :
    15*v^3*(g.eval z)^2 = -8*J := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := i) (b := 5) hs hc (by omega)
  have hw := hv.shifts (by decide) path
  have hA := h'.first.column_degree t.ap t.bp t.first
  have hB := h'.second.column_degree t.ap t.bp t.second
  have hx := congrArg border (inward_source t.first t.second (path.keep hj))
  rw [border_localJac] at hx
  obtain ⟨T,hd',hr,ht⟩ := hw.leading (by decide) t.ap t.bp t.first t.second
    (by omega) (by omega) hA
  apply OneTwentyFive.coefficient hu hA hB _ _ _ _ _ hd' hr ht
  · intro j hj h₁ h₆
    exact t.first.column_gap (gap hc hj (by omega))
  · intro j hj h₀ h₅ h₁₀
    exact t.second.column_gap (gap hc hj (by omega))
  · exact (t.first.initial_top t.bp).trans (by rw [path.border_eq.1,centered_top hp hf])
  · exact (t.second.initial_top t.bp).trans (by rw [path.border_eq.2,centered_top hq hf])
  · rw [show ((5:ℕ):ℤ)*↑(3*D:ℕ)+ -((i:ℤ)*↑(3*2:ℕ)) = 3 by omega,
      show ((5:ℕ):ℤ)*↑(5*D:ℕ)+ -((i:ℤ)*↑(5*2:ℕ)) = 5 by omega,
      show (-((i:ℤ)*↑(3*2:ℕ)) + -((i:ℤ)*↑(5*2:ℕ)) + i + ((5:ℕ):ℤ)*↑(8*D-c:ℕ)).toNat =
        0 by omega] at hx
    norm_num at hx ⊢
    linear_combination hx

end J2.Poles
