module

public import J2.MomentLimit.Reduced
public import J2.MomentLimit.Regular
public import J2.Moment.Prefix
public import J2.Transfer.Swap

/-! # The missing linear term in the reflected arc of a common light root -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Moment Light

variable {K : Type*} [Field K] {P Q : Plane K}
    {r s k d m l E F u j : ℕ} {J z : K} {p q : Polynomial K}

theorem short_arc (hd : 1 < d) (h : Deep d E (translateY p P)) (hl : p.coeff 1 = 0) :
    ∃ q : Polynomial K, q.natDegree < d ∧ q.coeff 1 = 0 ∧
      x K^E ∣ subst (x K) (x K^d*y K+along q) P := by
  let q := p %ₘ X^d
  let v := p /ₘ X^d
  have hh : (X:Polynomial K)^d ≠ 1 := by
    intro hh
    have := congrArg natDegree hh
    rw [natDegree_X_pow,natDegree_one] at this
    omega
  have he : q+X^d*v = p := modByMonic_add_div p _
  refine ⟨q,by simpa [q] using natDegree_modByMonic_lt p (monic_X_pow d) hh,?_,?_⟩
  · rw [← he,coeff_add,X_pow_dvd_iff.mp (dvd_mul_right _ v) 1 hd,add_zero] at hl
    exact hl
  have h' := h.subst_dvd (dvd_refl _) (dvd_mul_right _ (y K-along v))
  rw [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,← he,map_add,map_mul,
    map_pow,along_X] at h'
  rwa [show x K^d*(y K-along v)+(along q+x K^d*along v) = x K^d*y K+along q by ring] at h'

theorem reverse_no_linear (hd : 1 < d) (hl : p.coeff 1 = 0)
    (he : reindex (axis 0) d 1 (x K^d*y K+along p) = y K+along q) :
    q.coeff (d-1) = 0 := by
  have hh (g : Polynomial K) : slice (y K+along g) 0 = g := by
    rw [slice_add,slice_along,show slice (y K) 0 = 0 by
      simpa using slice_y_pow (K := K) 1 0,ite_eq_left rfl,zero_add]
  rw [← hh q,← he,slice_coeff]
  by_contra hn
  obtain ⟨e,he',hh'⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_eq_iff] at hh'
  have h₀ : slice (x K^d*y K+along p) 0 = p := by
    rw [slice_add,slice_x_pow_mul,slice_along,show slice (y K) 0 = 0 by
      simpa using slice_y_pow (K := K) 1 0,ite_eq_left rfl,mul_zero,zero_add]
  have ht : e = idx 1 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  apply MvPolynomial.mem_support_iff.mp he'
  rw [ht]
  change entry _ 1 0 = 0
  rw [← slice_coeff,h₀,hl]

variable [CharZero K] [IsAlgClosed K]

theorem reduced_pair (hp : Box P m E) (hq : Box Q l F)
    (he : localJac m l P Q = MvPolynomial.C J*x K^u) (hn : J ≠ 0)
    (hc : (m:ℤ)+l-u = j+1)
    (ht : (slice P E).eval 0 = 1) (ht' : (slice Q F).eval 0 = 1)
    (hv : (slice P E).natDegree = m) (hz : z ≠ 0) (ho : (slice P E).rootMultiplicity z = m)
    (hr : 0 < r) (hk : 0 < k) (hrs : r.Coprime s) (hd : 1 < d)
    (hm : m = r*k) (hl : l = s*k) (hE : E = d*m) (hF : F = d*l)
    (hL : GD.lightTest (d*k) 1 k = false) :
    ∃ p : Polynomial K, p.eval 0 = z⁻¹ ∧ p.coeff 1 = 0 ∧
      Deep d E (translateY p (Moment.turn m E P)) ∧
      Deep d F (translateY p (Moment.turn l F Q)) := by
  subst hm hl
  have hm := Nat.mul_pos hr hk
  have h₁ : 0 < E := hE ▸ Nat.mul_pos (by omega) hm
  have hj : localJac E F (Moment.turn (r*k) E P) (Moment.turn (s*k) F Q) =
      x K^(E+F-1)*(MvPolynomial.C (-J)*y K^j) := by
    rw [hp.turn_eqn hq he hc,show ((E:ℤ)+F-1).toNat = E+F-1 by omega]
    ring
  have h₂ : border (Moment.turn (s*k) F Q) ≠ 0 := by
    have hx := hq.turn_top ht'
    rw [slice_border] at hx
    intro h₀
    rw [h₀,coeff_zero] at hx
    exact zero_ne_one hx
  have h₃ : (border (Moment.turn (r*k) E P)).rootMultiplicity z⁻¹ = r*k := by
    rw [hp.border_reverse hv,order_reverse _ hz,ho]
  have h₄ := partner h₃ h₂ hm hd hE hF hj
  have hu := row_center_starts (show border (Moment.turn (r*k) E P) ≠ 0 by
    intro hh; rw [hh,rootMultiplicity_zero] at h₃; omega) h₃
  have ht₀ : localJac E F (center z⁻¹ (Moment.turn (r*k) E P))
      (center z⁻¹ (Moment.turn (s*k) F Q)) =
      x K^(E+F-1)*(MvPolynomial.C (-J)*(y K+MvPolynomial.C z⁻¹)^j) := by
    rw [center,localJac_subst_y,hj]; simp [y]
  obtain ⟨U,path,hU₀,hU⟩ := reduced_light hu (row_center_starts h₂ h₄) hr hk hrs hd hE hF
    ht₀ (by simp [hn,hz]) hL
  obtain ⟨p,hp₀,rfl⟩ := arc path
  have h₂' : Deep 2 (r*k*2) (translateY p (Moment.turn (r*k) E P)) := by
    have hw : Bound (inward d (↑(1:ℕ))) (translateY p (Moment.turn (r*k) E P))
        (-((d:ℤ)*↑(r*k:ℕ))) := by rw [Nat.cast_one,← Nat.cast_mul,← hE]; exact hU
    have hw' := weaken (u := 2) (v := 1) hw (by decide) (by omega)
    rw [Nat.cast_one,← Nat.cast_mul,mul_comm 2] at hw'
    exact hw'
  refine ⟨p,hp₀,hp.no_linear hq he hn hc ht hm h₁ (hp₀.trans_ne (inv_ne_zero hz)) h₂',hU,?_⟩
  apply unit_companion (F := F) (c := 1) hU₀ hm hE hd
    (W := translateY p (MvPolynomial.C (-J)*y K^j)) _ _ hU
  · rw [translateY,localJac_subst_y,hj]; simp [y,along_dy]
  · simp [translateY,border_along,hp₀,hn,hz]

theorem reduced_rectangle (hp : Box P m E) (hq : Box Q l F)
    (he : localJac m l P Q = MvPolynomial.C J*x K^u) (hn : J ≠ 0)
    (hc : (m:ℤ)+l-u = j+1)
    (ht : (slice P E).eval 0 = 1) (ht' : (slice Q F).eval 0 = 1)
    (hv : (slice P E).natDegree = m) (hz : z ≠ 0) (ho : (slice P E).rootMultiplicity z = m)
    (hr : 0 < r) (hk : 0 < k) (hrs : r.Coprime s) (hd : 1 < d)
    (hm : m = r*k) (hl : l = s*k) (hE : E = d*m) (hF : F = d*l)
    (hL : GD.lightTest (d*k) 1 k = false) :
    ∃ q : Polynomial K, q.natDegree < d ∧ q.coeff 1 = 0 ∧
      x K^E ∣ subst (x K) (x K^d*y K+along q) (Moment.turn m E P) := by
  obtain ⟨p,_,h₁,hp',_⟩ :=
    reduced_pair hp hq he hn hc ht ht' hv hz ho hr hk hrs hd hm hl hE hF hL
  exact short_arc hd hp' h₁

end J2.MomentLimit
