module

public import J2.DoubleSix.Angles
public import J2.DoubleSix.Carry

/-! # Leading tests on all three terminal branches -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}
variable [CharZero K] [IsAlgClosed K]

/-- A leading coefficient vanishes exactly when its multiplier vanishes
at the center. Integral translations before the terminal slope are allowed. -/
theorem detect {a b : ℕ} (hw : Visible K k b p)
    (h : Chart (center z P) (center z Q) 2 3 D c k)
    (hs : Sieve.children 2 3 D c k (Sieve.survives 2 3 k) = false)
    (hc : Nat.Coprime a b) (he : b*(5*D-c) = a*(5*k-1))
    (hd : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(2*k-1) = a*(p*(3*k)))
    (hn : a*(2*k)+(a*(p*(3*k))+1) ≤ b*N)
    (hv : Value (center z P) (center z (G*Q^p)) (2*k) N i v) :
    v = 0 ↔ (border G).eval z = 0 := by
  obtain ⟨U,V,path,g,t⟩ := h.forced hs hc he
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  rw [map_mul,map_pow] at hv
  obtain ⟨R,hr,hr',hdiv⟩ := read hv (Nat.mul_pos (by decide) h.kp) path t.ap t.bp
    t.first t.second hi hn ha
  rw [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at hdiv
  refine ⟨?_,mute ha (Nat.mul_pos (by decide) h.kp) hr hr' hdiv⟩
  intro hv
  rw [hv,zero_mul] at hr'
  by_contra hg
  obtain ⟨S,hS,hS',hS''⟩ := divide hr hr' hdiv hg
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hj' := t.end_eqn hj hd hd' (by
    have hp : 1 ≤ 5*k := by have := g.kp; omega
    rw [he,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,← add_mul])
  refine hw.raw h.kp ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (J := b*J/d)
    (by simpa [initialCol] using hj') ?_ hS hS' hS''
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
    (Nat.cast_ne_zero.mpr hd'.ne')

theorem fast (h : Chart (center z P) (center z Q) 2 3 3 7 1)
    (hv : Value (center z P) (center z (G*Q^1)) 2 100 4 v) :
    v = 0 ↔ (border G).eval z = 0 :=
  detect first h (by decide +kernel) (a := 2) (by decide) rfl (d := 1) rfl (by decide)
    rfl (by decide) hv

theorem slow (h : Chart (center z P) (center z Q) 2 3 6 8 1)
    (hv : Value (center z P) (center z (G*Q^3)) 2 100 44 v) :
    v = 0 ↔ (border G).eval z = 0 :=
  detect third h (by decide +kernel) (a := 11) (by decide) rfl (d := 1) rfl (by decide)
    rfl (by decide) hv

theorem early (h : Chart (center z P) (center z Q) 2 3 6 8 1)
    (hv : Value (center z P) (center z (G*Q^1)) 2 100 8 v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel)
    (by decide : Nat.Coprime 11 2) rfl
  rw [map_mul,map_pow] at hv
  obtain ⟨W,hw,_⟩ := carry hv (by decide) path
  rw [pow_one] at hw
  have hg : Bound (inward 11 2) W (-((↑(11:ℕ):ℤ)*↑(0:ℕ))) := by simpa using nonpos W 11 2
  exact hw.early (by decide) t.ap t.bp t.first (hg.initial_mul t.second).1 (by decide) (by decide)

theorem half (h : Chart (center z P) (center z Q) 2 3 6 9 3)
    (hv : Value (center z P) (center z (G*Q^1)) 6 100 6 v) :
    v = 0 ↔ (border G).eval z = 0 :=
  detect triple h (by decide +kernel) (a := 3) (by decide) rfl (d := 3) rfl (by decide)
    rfl (by decide) hv

end J2.DoubleSix
