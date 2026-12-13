module

public import J2.Poles.Split
public import J2.Residue.Lead

/-! # Reading individual residues at the terminal slope -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q U V : Plane K} {z v J : K}
  {r s D c γ k m n i N a b : ℕ} {f g : Polynomial K}

def initialCol (P : Plane K) (a b k : ℕ) :=
  border (reindex (inward a b) (-((a:ℤ)*k)) 1 P)

open MvPolynomial in
theorem Bound.initial_top (h : Bound (inward a b) P (-((a:ℤ)*k))) (hb : 0 < b) :
    (initialCol P a b k).coeff k = (border P).coeff k := by
  have he : wt (inward a b) (idx 0 k) = -((a:ℤ)*k) := by rw [wt_inward]; simp
  have hp := profile_coeff (homogeneous_face (inward a b) (-((a:ℤ)*k)) P)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) he
  rw [idx_right,coeff_face,ite_eq_left he] at hp
  rw [initialCol,h.border_reindex,border_coeff,hp]

open Polynomial Residue

theorem centered_top (h : border P = f^r) (hf : f = (X-C z)^k*g) :
    (border (center z P)).coeff (r*k) = (g.eval z)^r := by
  have hx := coeff_X_pow_mul ((g.comp (X+C z))^r) (r*k) 0
  rw [zero_add] at hx
  rw [border_center,h,hf,pow_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
    add_sub_cancel_right,mul_pow,← pow_mul,mul_comm k,hx,
    coeff_zero_eq_eval_zero,eval_pow,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem Residue.Value.leading (h : Value P Q m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (he : b*i+a*(m-1) = a*n) (hn : a*m+(a*n+1) ≤ b*N)
    (hd : (initialCol P a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(initialCol P a b m).coeff m ∧
      initialCol P a b m ∣ initialCol Q a b n - R := by
  obtain ⟨B,T,hT,hb',ht⟩ := h
  have hw := hT.zoom hm hb' ha hb hp hn
  have hne : initialCol P a b m ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  obtain ⟨R,u,hu,_,hr,h₁,h₂⟩ := hw.lead_coeff (Nat.lt_succ_self _) hd hne
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^(a*n)*_)
  refine ⟨R,hr,?_,h₂⟩
  rw [h₁,← he,entry_zoom a hb,ht,hu]
  rfl

end J2
