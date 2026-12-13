module

public import J2.Poles.EndForm
public import J2.Poles.Seventh

/-! # Leading residues and the strict inequality before the first contribution -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {A B R : Polynomial K}
  {D c k a b r s d m n N i : ℕ} {z J u v L : K} {f g : Polynomial K}

theorem Residue.Value.early (v₀ : Value P Q m N i v) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hi : b*i+a*(m-1) < a*n) (hn : a*m+a*n ≤ b*N) : v = 0 := by
  obtain ⟨_,_,hw,he,hv⟩ := v₀
  have t := hw.zoom hm he ha hb hp hn
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at t
  rw [← hv,← entry_zoom a hb]
  exact t.cancel hi (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)

variable [CharZero K]

theorem EndForm.double (h : EndForm 2 3 2 3 A B u L) (hu : u ≠ 0)
    (hd : R.degree < 4) (hr : R.coeff 3 = v*A.coeff 4) (hv : A ∣ B-R) :
    9*v^3*u^2 = -L :=
  Poles.Square.double hu h.da h.db (fun j hj _ _ => h.first j hj (by omega))
    (fun j hj _ _ _ => h.second j hj (by omega)) h.leadA h.leadB (by simpa using h.eqn) hd hr hv

theorem EndForm.triple (h : EndForm 2 3 3 2 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hd : R.degree < 6) (hr : R.coeff 5 = v*A.coeff 6) (hv : A ∣ B-R) :
    196*v^7*u^3 = 3*L^2 := by
  refine Poles.Square.triple hu h.da h.db ?_ ?_ h.leadA h.leadB hn (by simpa using h.eqn) hd hr hv
  · intro j h₀ h₂ h₄ h₆
    rcases le_or_gt j (2*3) with hj|hj
    · exact h.first j hj (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hj)
  · intro j h₁ h₃ h₅ h₇ h₉
    rcases le_or_gt j (3*3) with hj|hj
    · exact h.second j hj (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj)

theorem Chart.contribution [IsAlgClosed K] (h : Chart (center z P) (center z Q) r s D c k)
    (hp : border P = f^r) (hq : border Q = f^s)
    (hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((r+s)*D-c))
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hd : b*D = a*k+d) (hn : 0 < d)
    (hi : b*i+a*(r*k-1) = a*(s*k)) (ht : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hf : f = (X-C z)^k*g) (hv : Value (center z P) (center z Q) (r*k) N i v) :
    ∃ A B R : Polynomial K, EndForm r s k b A B (g.eval z) ((b:K)*J/d) ∧
      R.degree < ↑(r*k:ℕ) ∧ R.coeff (r*k-1) = v*A.coeff (r*k) ∧ A ∣ B-R := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  have hm := Nat.mul_pos h.rp h.kp
  have hh := t.endForm h' path hp hq hj hf hd hn (by
    rw [he,← add_mul]
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)])
  obtain ⟨T,hT,hr,hv⟩ := (hv.shifts hm path).leading hm t.ap t.bp t.first t.second hi ht hh.da
  exact ⟨_,_,T,hh,hT,hr,hv⟩

end J2
