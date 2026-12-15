module

public import J2.MomentOrder.Ceiling
public import J2.Poles.MonicChart
public import J2.Residue.ScaleZero

/-! # Moment ceilings without a monic normalization assumption -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q : Plane K} {a v : K}
    {m n N i r s D c k γ d E' F' : ℕ} {f : K[X]}

/-- Restoring the original leading coefficient multiplies the residue
by that coefficient. -/
theorem unscale (h : AtIndex (MvPolynomial.C a*P) Q m N i v) (ha : a ≠ 0) :
    AtIndex P Q m N i (a*v) := by
  obtain ⟨B,R,hp,he⟩ := h
  have ht := hp.scale 1 (one_ne_zero : (1:K) ≠ 0) (inv_ne_zero ha) 1
  have hr : entry (dilate 1 1 (1/(a⁻¹*(1:K)^m)) R) i (m-1) = a*v := by
    rw [entry_dilate,he]
    simp
  simpa only [dilate,map_one,one_mul,subst_id,← mul_assoc,← map_mul,inv_mul_cancel₀ ha] using
    (show AtIndex (dilate 1 1 a⁻¹ (MvPolynomial.C a*P)) (dilate 1 1 1 Q) m N i (a*v)
      from ⟨_,_,ht,hr⟩)

theorem power_top [CharZero K] [IsAlgClosed K] {p E F : ℕ} {c : ℤ}
    (hs : Source P Q E F c) (hb : c ≤ (E:ℤ)+F)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n) (hdeg : (border P).natDegree = m)
    (hm : 0 < m) (hγ : 0 < γ) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hc : ((γ:ℤ)-c)*m ≤ E')
    (hd : f.natDegree = d) (hmon : f.Monic) (hi : F*p*m+(d+1)*E < i*m+E*m)
    (h₀ : ∀ q < d, ∀ j, j*m+E*m ≤ F*p*m+(q+1)*E →
      ∃ g : K[X], g.Monic ∧ g.natDegree = q ∧
        ∀ v, AtIndex P (vertical g*Q^p) m N j v → v = 0) :
    AtIndex P (vertical f*Q^p) m N i 0 := by
  let a := (border P).leadingCoeff⁻¹
  have hn := leadingCoeff_ne_zero.mpr (show border P ≠ 0 by
    intro he; rw [he,natDegree_zero] at hdeg; omega)
  have ha : a ≠ 0 := inv_ne_zero hn
  have hl : (border (MvPolynomial.C a*P)).coeff m = 1 := by
    rw [map_mul,border_C,coeff_C_mul,← hdeg,coeff_natDegree]
    exact inv_mul_cancel₀ hn
  have h₁ := hp.C_mul a
  unfold Level at hq
  rw [dir_one] at h₁ hq
  obtain ⟨R,t⟩ := table ⟨h₁.axis_of_level (by omega),
    by rw [h₁.slice_corner,hl,map_one]⟩ hm hγ h₁ hq
  have hv : Bound (dir 1 γ) (Q^p) (↑(n*p:ℕ)*(γ:ℤ)) := by
    rw [Nat.cast_mul,mul_comm (n:ℤ),mul_assoc]
    exact hq.pow p
  obtain ⟨S,u⟩ := table t.monic hm hγ h₁ hv
  have hs' : Source (MvPolynomial.C a*P) Q E F c := by
    obtain ⟨J,hJ⟩ := hs
    refine ⟨a*J,?_⟩
    simpa only [map_one,one_mul,mul_one,hJ,← mul_assoc,← map_mul] using
      localJac_scale (↑E) (↑F) P Q a 1
  have hr : Order (invert γ m (MvPolynomial.C a*P)) (invert γ n Q) E' F' (γ-c) := by
    obtain ⟨J,hJ⟩ := t.source hs' hb he hf
    rw [Order,hJ]
    exact dvd_mul_left _ _
  have hr' := (hr.power p).as_ratio
  rw [← t.invert_power] at hr'
  have hz : AtIndex (MvPolynomial.C a*P) (vertical f*Q^p) m N i 0 := by
    refine reverse_test u hm hγ hr' he (F := F*p) (by rw [← add_mul,hf]; ring)
      hc hd hmon hi ?_
    intro q hpd j hj
    obtain ⟨g,hg,hgp,he⟩ := h₀ q hpd j hj
    exact ⟨g,hg,hgp,fun _ hv => (mul_eq_zero.mp (he _ (unscale hv ha))).resolve_left ha⟩
  simpa only [mul_zero] using unscale hz ha

theorem chart_top [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n) (hdeg : (border P).natDegree = m)
    (hm : 0 < m) (hγ : 0 < γ) (he : r*D+E' = m*γ) (hf : s*D+F' = n*γ)
    (hc : ((γ:ℤ)-c)*m ≤ E')
    (hd : f.natDegree = d) (hmon : f.Monic) (hi : s*D*m+(d+1)*(r*D) < i*m+r*D*m)
    (h₀ : ∀ p < d, ∀ j, j*m+r*D*m ≤ s*D*m+(p+1)*(r*D) →
      ∃ g : K[X], g.Monic ∧ g.natDegree = p ∧
        ∀ v, AtIndex P (vertical g*Q) m N j v → v = 0) :
    AtIndex P (vertical f*Q) m N i 0 := by
  have hb : (c:ℤ) ≤ ↑(r*D:ℕ)+↑(s*D:ℕ) := by
    rw [← Nat.cast_add,← add_mul]
    exact_mod_cast h.bound
  have hs : Source P Q (r*D) (s*D) c := by
    obtain ⟨J,_,hJ⟩ := h.equation
    exact ⟨J,by rw [← Nat.cast_add,← add_mul,← Nat.cast_sub h.bound,Int.toNat_natCast,hJ]⟩
  simpa only [pow_one] using power_top (p := 1) (i := i) (N := N) hs hb hp hq hdeg hm hγ
    he hf hc hd hmon (by simpa only [mul_one] using hi) (by simpa only [mul_one,pow_one] using h₀)

end J2.MomentOrder
