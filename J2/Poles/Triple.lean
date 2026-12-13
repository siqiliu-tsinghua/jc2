module

public import J2.Poles.TripleLaw
public import J2.Poles.Forced

/-! # The fifth-power relation after all integer translations -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {J z v : K} {f g : Polynomial K} {D c N i : ℕ}

private theorem gap {n j : ℕ} (hc : Nat.Coprime i 4) (hj : j ≤ n) (hn : ¬4 ∣ n-j) :
    ¬((4:ℕ):ℤ) ∣ (i:ℤ)*((n:ℤ)-j) := by
  rw [← Nat.cast_sub hj,← Nat.cast_mul,Int.natCast_dvd_natCast]
  exact fun h => hn (hc.symm.dvd_of_dvd_mul_left h)

theorem triple_value (h : Chart (center z P) (center z Q) 3 4 D c 3)
    (hp : border P = f^3) (hq : border Q = f^4)
    (hj : localJac (↑(3*D:ℕ)) (↑(4*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^(7*D-c))
    (hc : i.Coprime 4) (hd : 4*D = 3*i+1) (he : 7*D-c = 5*i)
    (hs : Sieve.children 3 4 D c 3 (Sieve.survives 3 4 3) = false)
    (hn : 21*i+1 ≤ 4*N) (hf : f = (X-C z)^3*g) (hu : g.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 9 N i v) :
    TripleLaw J (g.eval z) v := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := i) (b := 4) hs hc (by omega)
  have hw := hv.shifts (by decide) path
  have hA := h'.first.column_degree t.ap t.bp t.first
  have hB := h'.second.column_degree t.ap t.bp t.second
  have hx := congrArg border (inward_source t.first t.second (path.keep hj))
  rw [border_localJac] at hx
  obtain ⟨T,hd',hr,ht⟩ := hw.leading (by decide) t.ap t.bp t.first t.second
    (by omega) (by omega) hA
  apply Triple.coefficient hu hA hB _ _ _ _ _ hd' hr ht
  · intro j hj h₁ h₅ h₉
    exact t.first.column_gap (gap hc hj (by omega))
  · intro j hj h₀ h₄ h₈ h₁₂
    exact t.second.column_gap (gap hc hj (by omega))
  · exact (t.first.initial_top t.bp).trans (by rw [path.border_eq.1,centered_top hp hf])
  · exact (t.second.initial_top t.bp).trans (by rw [path.border_eq.2,centered_top hq hf])
  · rw [show ((4:ℕ):ℤ)*↑(3*D:ℕ)+ -((i:ℤ)*↑(3*3:ℕ)) = 3 by omega,
      show ((4:ℕ):ℤ)*↑(4*D:ℕ)+ -((i:ℤ)*↑(4*3:ℕ)) = 4 by omega,
      show (-((i:ℤ)*↑(3*3:ℕ)) + -((i:ℤ)*↑(4*3:ℕ)) + i + ((4:ℕ):ℤ)*↑(7*D-c:ℕ)).toNat =
        0 by omega] at hx
    norm_num at hx ⊢
    linear_combination hx

end J2.Poles
