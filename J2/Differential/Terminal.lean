module

public import J2.Differential.Transport
public import J2.Poles.EndForm

/-! # A terminal simple root detects a nonzero differential -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] {P Q U V T W : Plane K} {z : K} {f g h : K[X]}
    {a b m n j r s q c k l i : ℕ} {E F : ℤ}

variable [CharZero K] [IsAlgClosed K] {D d : ℕ}

theorem terminal_ne (u : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (he : b*D = a*k+d) (hd : 0 < d) (hn : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (ht : Starts T k) (hb : Bound (inward a b) T (-((a:ℤ)*k))) :
    localJac (↑(r*D:ℕ)) D P T ≠ 0 := by
  obtain ⟨J,hJ,hj⟩ := u.equation
  let A := initialCol P a b (r*k)
  let B := initialCol Q a b (s*k)
  let L := initialCol T a b k
  have hA : A.natDegree = r*k := u.first.column_degree t.ap t.bp t.first
  have hL : L.natDegree = k := ht.column_degree t.ap t.bp hb
  have hp : 0 < A.natDegree := hA.symm ▸ Nat.mul_pos u.rp u.kp
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root A (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]; simp [hp.ne'])
  have hs : A.rootMultiplicity v = 1 := by
    apply simple_order hv
    intro hz
    have hg : r*A*derivative B-s*derivative A*B = C ((b:K)*J/d) := t.end_eqn hj he hd hn
    have hx := congrArg (eval v) hg
    rw [eval_sub,eval_mul,eval_mul,(show A.eval v = 0 from hv),mul_zero,zero_mul,
      eval_mul,eval_mul,hz,mul_zero,zero_mul,sub_zero,eval_C] at hx
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
      (Nat.cast_ne_zero.mpr hd.ne') hx.symm
  intro hz
  have hf := congrArg border (reindex_inward t.first hb (↑(r*D:ℕ)) D)
  rw [hz,mul_zero,map_zero,map_zero,border_localJac,
    show (b:ℤ)*↑(r*D:ℕ) + -((a:ℤ)*↑(r*k:ℕ)) = (d:ℤ)*↑r by
      have h : (b:ℤ)*D = a*(k:ℤ)+d := by exact_mod_cast he
      push_cast; linear_combination (r:ℤ)*h,
    show (b:ℤ)*D + -((a:ℤ)*k) = d by
      have h : (b:ℤ)*D = a*(k:ℤ)+d := by exact_mod_cast he
      omega,
    sub_eq_zero,mul_comm (derivative _)] at hf
  have hr : RowRel (d*r:ℤ) d A L := hf
  have ho := hr.orders (by exact_mod_cast Nat.mul_pos hd u.rp)
    (ne_zero_of_natDegree_gt hp) (ne_zero_of_natDegree_gt (hL.symm ▸ u.kp)) hp v
  rw [hs,mul_assoc,Nat.cast_one,mul_one] at ho
  have h₁ : r*L.rootMultiplicity v = 1 := by
    exact_mod_cast (mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) (ho.trans (mul_one _).symm))
  have := Nat.le_of_dvd (by decide : 0 < 1) (show r ∣ 1 from ⟨_,h₁.symm⟩)
  exact u.left.not_ge this

omit [CharZero K] [IsAlgClosed K] in
theorem translate_zero (p : K[X]) (hz : localJac E F P T = 0) :
    localJac E F (translateY p P) (translateY p T) = 0 := by
  rw [translateY,localJac_subst_y,hz,map_zero,zero_mul]

theorem end_ne (hu : Chart (center z P) Q r s D c k)
    (ht : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hx : b*D = a*k+d) (hd : 0 < d)
    (hw : x K^q ∣ P-T^r) (hq : 0 < q) (hl : a*k ≤ b*q) :
    localJac (↑(r*D:ℕ)) D P T ≠ 0 := by
  obtain ⟨U,V,path,u,t⟩ := hu.forced ht hc he
  obtain ⟨p,_,rfl⟩ := arc path
  have hv := at_arc_power hw p
  have hs := starts_pow u.first hv.choose_spec hq u.left.le
  have h₁ := hs.power_bound u.first u.kp u.left t.first hv hl hq
  have hh : b*((r+s)*D-c)+a = a*(r*k+s*k) := by
    rw [he]
    have hn := Nat.mul_pos (Nat.add_pos_left u.rp s) u.kp
    rw [← add_mul,Nat.mul_sub,mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right a hn)
  exact fun hz => terminal_ne u t hx hd hh hs h₁ (translate_zero p hz)

theorem end_order (hu : Chart (center z P) Q r s D c k)
    (ht : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hw : x K^q ∣ P-T^r) (hq : 0 < q) (hl : a*k ≤ b*q)
    (hs : First (localJac E F P T) n h) :
    a*(r*k+k-1) ≤ b*n+a*h.rootMultiplicity z := by
  obtain ⟨U,V,path,u,t⟩ := hu.forced ht hc he
  obtain ⟨p,hp,rfl⟩ := arc path
  exact arc_order hp u.first u.kp u.left t.first hw hq hl hs

theorem end_error (hu : Chart (center z P) Q r s D c k)
    (ht : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hr : PowerRow r P q g) :
    (r-1)*k ≤ g.rootMultiplicity z ∨ a*(r*k) ≤ b*q+a*g.rootMultiplicity z := by
  obtain ⟨U,V,path,u,t⟩ := hu.forced ht hc he
  exact hr.order u.left u.kp path u.first t.first t.bp

omit [CharZero K] [IsAlgClosed K] in
theorem focus_ne (hp : Bound (inward a b) P (-((a:ℤ)*↑(r*m:ℕ))))
    (ht : Bound (inward a b) T (-((a:ℤ)*m)))
    {A B : ℤ} (hA : b*E-↑(a*(r*m):ℕ) = A) (hB : b*F-↑(a*m:ℕ) = B)
    (hn : localJac A B (focus a b (r*m) P) (focus a b m T) ≠ 0) :
    localJac E F P T ≠ 0 := by
  intro hz
  apply hn
  rw [← hA,← hB,Nat.cast_mul,Nat.cast_mul a m,sub_eq_add_neg,sub_eq_add_neg,focus,focus,
    reindex_inward hp ht,hz,mul_zero,map_zero]

end J2.Differential
